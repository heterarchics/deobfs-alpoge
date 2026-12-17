import Proofs.valuation_geometric_conditions

noncomputable section

namespace bounded_height_framework.valuation_geometric_conditions

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main
open Equiv

namespace valuation_map_and_derivation_transfer

theorem valuation_map_monotone_valuation_map_and_derivation_transfer {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : log_cubed_bound x ≤ log_cubed_bound y := by
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  unfold log_cubed_bound
  rw [dif_neg hx, dif_neg hy]
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem valuation_map_injective_on_kernel {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : valuation_int_part x = 0)
    (hy0 : valuation_int_part y = 0) (h : log_cubed_bound x ≤ log_cubed_bound y) : x ≤ y := by
  unfold log_cubed_bound at h
  unfold valuation_int_part at hx0 hy0
  rw [dif_neg hx, dif_neg hy] at h
  rw [dif_neg hx, neg_eq_zero] at hx0
  rw [dif_neg hy, neg_eq_zero] at hy0
  rw [← WithZero.coe_unzero hx, ← WithZero.coe_unzero hy, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [hx0, hy0]⟩

theorem derivation_weight_zero_equiv {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) :
    S.w d g = 0 ↔ S.base_valuation g = 0 := by
  rw [Valuation.zero_iff, Valuation.zero_iff]

theorem derivation_weight_monotone_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w d g ≤ S.w d h) : S.base_valuation g ≤ S.base_valuation h := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh : h ≠ 0 := fun hh =>
    hgd (le_antisymm (by rw [hh, Valuation.map_zero] at hgh; exact hgh) zero_le)
  apply valuation_map_injective_on_kernel ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
    (S.valuation_int_zero g) (S.valuation_int_zero h)
  rw [← S.size d g, ← S.size d h]
  exact valuation_map_monotone_valuation_map_and_derivation_transfer hgd hgh

theorem derivation_weight_equal {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.w d g = S.w d h) : S.base_valuation g = S.base_valuation h :=
  le_antisymm (derivation_weight_monotone_valuation_map_and_derivation_transfer S d hgh.le) (derivation_weight_monotone_valuation_map_and_derivation_transfer S d hgh.ge)

namespace one_d_propagation

theorem valuation_map_injective_kernel {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : valuation_int_part x = 0)
    (hy0 : valuation_int_part y = 0) (h : log_cubed_bound x = log_cubed_bound y) : x = y :=
  le_antisymm (valuation_map_injective_on_kernel hx hy hx0 hy0 h.le)
    (valuation_map_injective_on_kernel hy hx hy0 hx0 h.ge)

theorem derivation_valuation_nonzero_bound : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d : (C.S y).Dir), bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S y).w d) ((C.S y).δ d) u = bounded_height_framework.valuation_dichotomy_main.total_rank_sum D (C.S y).base_valuation (C.S y).δ0 u ∧
      bounded_height_framework.valuation_dichotomy_main.total_rank_sum D (C.S y).base_valuation (C.S y).δ0 u ≠ 0 := by
  intro G saturation_connectedness_transfer K F _ _ _ _ _ D u h_solution_exists h_extra_12 B hB C y d
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  have is_unit_preserved_under_ring_map : algebraMap K F 2 = 2 := map_ofNat _ 2
  have h2 : (2 : F) ≠ 0 := by
    rw [← is_unit_preserved_under_ring_map]; exact (map_ne_zero_iff _ (algebraMap K F).injective).2 h2K
  have aeval_homogeneous_scaling_span_integrality_transcendence : (C.S y).base_valuation 2 < 1 := by
    have := (C.S y).small
    simpa using this
  have exists_lift_with_decomposition : (C.S y).w d 2 = (C.S y).base_valuation 2 := by
    refine valuation_map_injective_kernel ((Valuation.ne_zero_iff _).2 h2) ((Valuation.ne_zero_iff _).2 h2)
      ?_ ((C.S y).valuation_int_zero 2) ((C.S y).size d 2)
    have := (C.S y).const d 2
    rwa [is_unit_preserved_under_ring_map] at this
  have lift_weight_lt_one : (C.S y).w d 2 < 1 := exists_lift_with_decomposition ▸ aeval_homogeneous_scaling_span_integrality_transcendence
  obtain ⟨t, hBt, -⟩ := C.set_deriv_val_cond y
  obtain ⟨q0, zero_character_bounded_denominator⟩ := G.1.1.1 K F D u h_solution_exists (C.S y).base_valuation (C.S y).δ0 t aeval_homogeneous_scaling_span_integrality_transcendence (C.S y).alpha_idempotent_on_projection hBt.1
  have r_nonneg := (G.1.2.1 K F D u h_solution_exists (C.S y).base_valuation (C.S y).δ0 q0 aeval_homogeneous_scaling_span_integrality_transcendence (C.S y).alpha_idempotent_on_projection zero_character_bounded_denominator).1
  have h_has_fderiv_2 := (G.1.2.1 K F D u h_solution_exists ((C.S y).w d) ((C.S y).δ d) (C.q y d) lift_weight_lt_one ((C.S y).ap d)
    (C.frob y d)).1
  have hlg := G.1.2.2.1 K F D u h_solution_exists (C.S y) q0 (C.q y) ⟨t, hBt⟩ zero_character_bounded_denominator (C.frob y) d
  have hodd : valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
    (saturation_connectedness_transfer K F D u h_solution_exists h_extra_12 B hB C).1.2 y |>.1 d
  have exists_block_diagonal_realization : valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D (C.S y).base_valuation (C.S y).δ0 u) = 0 := by
    obtain ⟨g, -, hg, -⟩ :=
      (G.2.2.2.2.2.2.2.2.2 K F D u h_solution_exists (C.S y).base_valuation (C.S y).base_valuation (C.S y).δ0 q0).1 (fun _ _ => Iff.rfl)
    rw [hg]; exact (C.S y).valuation_int_zero g
  exact ⟨valuation_map_injective_kernel h_has_fderiv_2 r_nonneg hodd exists_block_diagonal_realization hlg, r_nonneg⟩

theorem derivation_condition_perm_invariant_valuation_injectivity_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Perm (Fin 4)) : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) where
  eq := by
    show ∑ i, u (σ i) = 0
    rw [Equiv.sum_comp σ u]
    exact h.eq
  ne i := h.ne (σ i)
  off i j hij := h.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, hij⟩ := h.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem valuation_multiplicative_valuation_injectivity_and_permutation_symmetry {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b ∧ valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold log_cubed_bound valuation_int_part
  simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  constructor
  · rfl
  · rw [← neg_add]; rfl

theorem derivation_direction_nonempty_from_special_element {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) {t : F} (ht : is_special_element_valuation_dichotomy_main S.base_valuation t) : Nonempty S.Dir := by
  by_contra kernel_nonzero_3
  rw [not_nonempty_iff] at kernel_nonzero_3
  obtain ⟨c, hc⟩ := S.scale t
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, Valuation.zero_iff] at hc
    exact ht.1 hc
  obtain ⟨c', hc'⟩ := S.regular (t / algebraMap K F c) (fun d => kernel_nonzero_3.elim d)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(c * c')) two_pos
  have h1 := ht.2.1 (algebraMap K F a) 1
  have h2 : algebraMap K F a ^ 2 + t * 1 ^ 2 =
      algebraMap K F c * (t / algebraMap K F c - algebraMap K F c') := by
    rw [← map_pow, ha, map_neg, map_mul]
    field_simp
    ring
  rw [h2, Valuation.map_mul, Valuation.map_one, one_pow, mul_one] at h1
  have h_aeval_eq_submodule : S.base_valuation (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have h3 : S.base_valuation (algebraMap K F c) * S.base_valuation (t / algebraMap K F c - algebraMap K F c') <
      S.base_valuation (algebraMap K F c) := mul_lt_of_lt_one_right (zero_lt_iff.2 h_aeval_eq_submodule) hc'
  rw [h1, ← hc] at h3
  exact lt_irrefl _ (lt_of_le_of_lt (le_max_right _ _) h3)

theorem valuation_sum_triangle_inequality {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (a b : F) : valuation_lt_r w v (a + b) ≤ max (valuation_lt_r w v a) (valuation_lt_r w v b) := by
  have key : ∀ x y : F, w x ≤ w y → valuation_lt_r w v x ≤ valuation_lt_r w v y := by
    intro x y h
    unfold valuation_lt_r
    have hr : ∀ e : F, (∏ i, v i) ^ 2 * e ^ 7 / v 0 = (∏ i, v i) ^ 2 / v 0 * e ^ 7 :=
      fun e => by ring
    rw [hr, hr, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left' h 7) _) 7
  rcases le_total (w a) (w b) with h | h
  · exact (key _ _ ((w.map_add a b).trans (max_le h le_rfl))).trans (le_max_right _ _)
  · exact (key _ _ ((w.map_add a b).trans (max_le le_rfl h))).trans (le_max_left _ _)

theorem derivation_weight_bound_with_kernel_element {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {R : Γ} (hR : valuation_int_part R = 0) (r_nonneg : R ≠ 0)
    {g h : F} (hgh : S.w d g ≤ S.w d h * R) : S.base_valuation g ≤ S.base_valuation h * R := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hh : h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero, zero_mul] at hgh
    exact hgd (le_antisymm hgh zero_le)
  have height_bound_with_discriminant_height_and_lattice_definitions : S.base_valuation h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  have h_div_case : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 hh
  obtain ⟨l1, -⟩ := valuation_multiplicative_valuation_injectivity_and_permutation_symmetry h_div_case r_nonneg
  obtain ⟨relative_measure_of_cell_submodule, approx_zero_diophantine_approximation_main_3⟩ := valuation_multiplicative_valuation_injectivity_and_permutation_symmetry height_bound_with_discriminant_height_and_lattice_definitions r_nonneg
  apply valuation_map_injective_on_kernel ((Valuation.ne_zero_iff _).2 hg) (mul_ne_zero height_bound_with_discriminant_height_and_lattice_definitions r_nonneg) (S.valuation_int_zero g)
    (by rw [approx_zero_diophantine_approximation_main_3, S.valuation_int_zero h, hR, add_zero])
  rw [relative_measure_of_cell_submodule, ← S.size d g, ← S.size d h, ← l1]
  exact valuation_map_monotone_valuation_map_and_derivation_transfer hgd hgh

theorem derivation_valuation_power_bound_valuation_injectivity_and_permutation_symmetry : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ F} _ _ _ {D} u {_} C =>
    ∀ y, (∃ q0 : F → F, q_add_mul_structure (C.S y).base_valuation (C.S y).δ0 q0) ∧ ∀ q0 : F → F, q_add_mul_structure (C.S y).base_valuation (C.S y).δ0 q0 →
      main_arithmetic_geometry_results D (C.S y).base_valuation (C.S y).δ0 q0 u ∧ ∀ (σ : Perm (Fin 4)) E, solution_form D (C.S y).base_valuation (C.S y).δ0 q0 (u ∘ σ) E →
        valuation_lt_r (C.S y).base_valuation (u ∘ σ) E ≤ (C.S y).base_valuation 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.total_rank_sum D (C.S y).base_valuation (C.S y).δ0 u := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C y
  obtain ⟨t, ht, -, -⟩ := C.set_deriv_val_cond y
  have h_j_bound_2 : (C.S y).base_valuation 2 < 1 := by simpa using (C.S y).small
  refine ⟨hG.1.1.1 K F D u sub_equiv_inductive_4 (C.S y).base_valuation (C.S y).δ0 t h_j_bound_2 (C.S y).alpha_idempotent_on_projection ht.1, ?_⟩
  intro q0 zero_character_bounded_denominator
  have h_alg_indep_exists : ∃ t, alg_indep_data_algebraic_independence_bounding (C.S y) t := ⟨t, ht⟩
  obtain ⟨d⟩ := derivation_direction_nonempty_from_special_element (C.S y) ht.1
  obtain ⟨h_has_fderiv_2, r_nonneg⟩ := derivation_valuation_nonzero_bound hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y d
  obtain ⟨h_t_eq_s, hq_exists⟩ := hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C
  have homogeneous_lift_valuation_coefficient_matrix_encoding : valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D (C.S y).base_valuation (C.S y).δ0 u) = 0 := by
    have h := (h_t_eq_s.2 y).1 d
    unfold bounded_height_framework.valuation_dichotomy_main.ratio_mod_p at h
    rwa [h_has_fderiv_2] at h
  have left_factor_ne_zero : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_val_ge_one : valuation_int_part (1 : Γ) = 0 := by
    unfold valuation_int_part
    rw [dif_neg one_ne_zero]
    rfl
  have h_derivation_kernel : (C.S y).w d 2 < 1 := by
    have specialized_chart_implication : valuation_int_part ((C.S y).w d 2) = 0 := by
      have h := (C.S y).const d 2
      rwa [map_ofNat] at h
    rw [← not_le]
    intro h1
    have h := valuation_map_monotone_valuation_map_and_derivation_transfer one_ne_zero h1
    rw [(C.S y).size d 2] at h
    exact absurd (valuation_map_injective_on_kernel one_ne_zero ((Valuation.ne_zero_iff _).2 left_factor_ne_zero) h_val_ge_one
      ((C.S y).valuation_int_zero 2) h) (not_le.2 h_j_bound_2)
  have hsymm := hG.1.2.1 K F D u sub_equiv_inductive_4 (C.S y).base_valuation (C.S y).δ0 q0 h_j_bound_2 (C.S y).alpha_idempotent_on_projection zero_character_bounded_denominator
  have hbound : ∀ (σ : Perm (Fin 4)) E, solution_form D (C.S y).base_valuation (C.S y).δ0 q0 (u ∘ σ) E →
      valuation_lt_r (C.S y).base_valuation (u ∘ σ) E ≤ (C.S y).base_valuation 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.total_rank_sum D (C.S y).base_valuation (C.S y).δ0 u := by
    intro σ E hE
    obtain ⟨σ', E', hσ', h_k_exists⟩ := (hG.1.2.2.2.1 K F D u sub_equiv_inductive_4 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      h_derivation_kernel ((C.S y).ap d) (C.frob y d)).1 (σ 0)
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        solution_form D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ', E'), hσ', h_k_exists⟩
    have norm_sq_le_bound : normed_field_to_absolute_value_eq_norm D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        valuation_lt_r ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold normed_field_to_absolute_value_eq_norm
      exact dif_pos hex
    have hc := hex.choose_spec
    generalize hex.choose = c at norm_sq_le_bound hc
    obtain ⟨hc0, norm_inv_two_complex_le_one⟩ := hc
    have hτ : (σ⁻¹ * c.1) 0 = 0 := by simp [Perm.mul_apply, hc0]
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * c.1) = u ∘ c.1 := by
      funext i
      simp
    have hA := hG.1.2.2.2.2.1 K F D (u ∘ σ) (derivation_condition_perm_invariant_valuation_injectivity_and_permutation_symmetry sub_equiv_inductive_4 σ) (C.S y) q0 (C.q y)
      h_alg_indep_exists zero_character_bounded_denominator (C.frob y) d (σ⁻¹ * c.1) E c.2 hτ hE (by rw [hcomp]; exact norm_inv_two_complex_le_one)
    rw [hsymm.2.1 σ] at hA
    have norm_sq_eq_x : valuation_lt_r (C.S y).base_valuation (u ∘ σ) c.2 = valuation_lt_r (C.S y).base_valuation (u ∘ c.1) c.2 := by
      unfold valuation_lt_r
      have hp : ∀ τ : Perm (Fin 4), ∏ i, (u ∘ τ) i = ∏ i, u i := fun τ => Equiv.prod_comp τ u
      rw [hp σ, hp c.1]
      simp only [Function.comp_apply, hc0]
    have he : valuation_lt_r (C.S y).base_valuation (u ∘ c.1) c.2 ≤
        (C.S y).base_valuation 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.total_rank_sum D (C.S y).base_valuation (C.S y).δ0 u := by
      have hq := hq_exists y d (σ 0)
      rw [norm_sq_le_bound, h_has_fderiv_2] at hq
      unfold valuation_lt_r at hq ⊢
      rw [← Valuation.map_pow, ← Valuation.map_pow] at hq ⊢
      exact derivation_weight_bound_with_kernel_element (C.S y) d homogeneous_lift_valuation_coefficient_matrix_encoding r_nonneg hq
    have hsum := valuation_sum_triangle_inequality (C.S y).base_valuation (u ∘ σ) (E - c.2) c.2
    rw [sub_add_cancel, norm_sq_eq_x] at hsum
    exact hsum.trans (max_le hA he)
  refine ⟨?_, hbound⟩
  intro σ E hE
  have exists_lift_with_decomposition : (C.S y).base_valuation 2 ^ 49 < 1 := pow_lt_one₀ zero_le h_j_bound_2 (by norm_num)
  exact lt_of_le_of_lt (hbound σ E hE) (mul_lt_of_lt_one_left (zero_lt_iff.2 r_nonneg) exists_lift_with_decomposition)

theorem derivation_weight_of_two_lt_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h0 : S.base_valuation 2 < 1 := by have := S.small; simpa using this
  by_cases h2 : (2 : F) = 0
  · rw [h2, Valuation.map_zero]; exact zero_lt_one
  have hd : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hw0 : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have specialized_chart_implication : valuation_int_part (S.w d 2) = 0 := by have := S.const d 2; rwa [map_ofNat] at this
  exact lt_of_le_of_lt (valuation_map_injective_on_kernel hd hw0 specialized_chart_implication (S.valuation_int_zero 2) (by rw [S.size d 2])) h0

theorem valuation_difference_triangle_inequality {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (E E' : F) : valuation_lt_r w v E ≤ max (valuation_lt_r w v (E - E')) (valuation_lt_r w v E') := by
  have h : w E ≤ max (w (E - E')) (w E') := by
    have := w.map_add (E - E') E'; rwa [sub_add_cancel] at this
  unfold valuation_lt_r
  simp only [map_div₀, map_mul, map_pow]
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (by gcongr; exact zero_le)
  · exact le_max_of_le_right (by gcongr; exact zero_le)

theorem nonarchimedean_4perm_invariance {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp σ u
  ne := fun i => h.ne (σ i)
  off := fun i j hij => h.off (σ i) (σ j) (fun e => hij (σ.injective e))
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, hij⟩ := h.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using hij⟩

theorem bound_under_permutation : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y d, main_arithmetic_geometry_results D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u ∧ ∀ (σ : Perm (Fin 4)) E,
      solution_form D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E →
        valuation_lt_r ((C.S y).w d) (u ∘ σ) E ≤ (C.S y).w d 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S y).w d) ((C.S y).δ d) u := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C y d
  have hBA := derivation_valuation_nonzero_bound hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y d
  have hQ' := hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C
  obtain ⟨⟨hAlg, h_axioms_conj, h_intro_26, h_alg_bound, h_alg_component, h_group_prop⟩, -⟩ := hG
  have h2 := derivation_weight_of_two_lt_one (C.S y) d
  have lt_max_right := (C.S y).ap d
  have h_extra_hypothesis_3 := C.frob y d
  have key : ∀ (σ : Perm (Fin 4)) E,
      solution_form D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) E → valuation_lt_r ((C.S y).w d) (u ∘ σ) E ≤
        max ((C.S y).w d 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S y).w d) ((C.S y).δ d) u)
        (normed_field_to_absolute_value_eq_norm D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0)) := by
    intro σ E hE
    have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = σ 0 ∧
        solution_form D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ c.1) c.2 := ⟨(σ, E), rfl, hE⟩
    have norm_sq_le_bound : normed_field_to_absolute_value_eq_norm D ((C.S y).w d) ((C.S y).δ d) (C.q y d) u (σ 0) =
        valuation_lt_r ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold normed_field_to_absolute_value_eq_norm; rw [dif_pos hex]
    have hc := hex.choose_spec
    have hcomp : (u ∘ σ) ∘ ⇑(σ⁻¹ * hex.choose.1) = u ∘ hex.choose.1 := by
      ext i; simp
    have hN := ((h_alg_bound K F D (u ∘ σ) (nonarchimedean_4perm_invariance sub_equiv_inductive_4 σ) _ _ _ h2 lt_max_right h_extra_hypothesis_3).2 E hE).2
      (σ⁻¹ * hex.choose.1) hex.choose.2 (by simp [Perm.mul_apply, hc.1])
      (by rw [hcomp]; exact hc.2)
    rw [(h_axioms_conj K F D u sub_equiv_inductive_4 _ _ _ h2 lt_max_right h_extra_hypothesis_3).2.1 σ] at hN
    have h_c_prime : valuation_lt_r ((C.S y).w d) (u ∘ σ) hex.choose.2 =
        valuation_lt_r ((C.S y).w d) (u ∘ hex.choose.1) hex.choose.2 := by
      unfold valuation_lt_r
      simp only [Function.comp_apply, hc.1, Equiv.prod_comp]
    rw [norm_sq_le_bound, ← h_c_prime]
    exact le_trans (valuation_difference_triangle_inequality _ _ E hex.choose.2) (max_le_max hN le_rfl)
  refine ⟨fun σ E hE => lt_of_le_of_lt (key σ E hE) (max_lt ?_ ?_), fun σ E hE =>
    le_trans (key σ E hE) (max_le le_rfl (hQ'.2 y d (σ 0)))⟩
  · have hR : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S y).w d) ((C.S y).δ d) u ≠ 0 := by rw [hBA.1]; exact hBA.2
    have hp : (C.S y).w d 2 ^ 49 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 hR) hp
  · obtain ⟨Y, -, h_r_bound_le_qy, h_bound_plus_kappa⟩ := (hQ'.1.2 y).2 (σ 0) d |>.2 (by simp)
    rw [hBA.1]; exact lt_of_le_of_lt h_r_bound_le_qy h_bound_plus_kappa

theorem derivation_valuation_mul_valuation_injectivity_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g * h) = derivative_ratio_valuation_dichotomy_main D g + derivative_ratio_valuation_dichotomy_main D h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring

theorem derivation_valuation_div {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g / h) = derivative_ratio_valuation_dichotomy_main D g - derivative_ratio_valuation_dichotomy_main D h := by
  have h1 : derivative_ratio_valuation_dichotomy_main D (g / h * h) = derivative_ratio_valuation_dichotomy_main D (g / h) + derivative_ratio_valuation_dichotomy_main D h :=
    derivation_valuation_mul_valuation_injectivity_and_permutation_symmetry D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring

theorem derivation_valuation_div_chain {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (a / c) = derivative_ratio_valuation_dichotomy_main D (a / b) + derivative_ratio_valuation_dichotomy_main D (b / c) := by
  rw [derivation_valuation_div D ha hc, derivation_valuation_div D ha hb,
    derivation_valuation_div D hb hc]; ring

theorem nonarchimedean_4perm_invariance_v2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Perm (Fin 4)) : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (fun h => hij (σ.injective h))
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem valuation_4perm_symmetry {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · exact Finset.sup_le fun i _ => by
      have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
      simpa using this

theorem pp_permutation_reindex {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [valuation_4perm_symmetry]; rfl

theorem pp_symmetry_valuation_injectivity_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  have h : derivative_ratio_valuation_dichotomy_main D (u j / u i) = -derivative_ratio_valuation_dichotomy_main D (u i / u j) := by
    rw [derivation_valuation_div D (hu j) (hu i), derivation_valuation_div D (hu i) (hu j)]; ring
  rw [h, neg_pow, mul_comm (u j) (u i)]
  congr 1
  rw [show (-1 : F) ^ 7 = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg]

theorem perm_invariance_valuation_injectivity_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ σ) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  simp only [pp_permutation_reindex]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · exact Finset.sup_le fun c _ => by
      have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa using this

theorem relation_4perm_invariance {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F}
    (hR : ∀ σ : Perm (Fin 4), bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ (u ∘ σ) = bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u) (hL : main_arithmetic_geometry_results D w δ q u)
    (τ : Perm (Fin 4)) : main_arithmetic_geometry_results D w δ q (u ∘ τ) := by
  intro σ E hE
  rw [hR]
  exact hL (τ * σ) E hE

theorem is_swap_composition_valuation_injectivity_and_permutation_symmetry {F : Type} (u : Fin 4 → F) :
    swap_last_two u = u ∘ (swap 0 2 * swap 1 3 : Perm (Fin 4)) := by
  funext i; fin_cases i <;> rfl

theorem is_conditional_swap {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sorted_index_map w u = u ∘ ((if w (u 1) < w (u 0) then swap 0 1 else 1 : Perm (Fin 4)) *
      (if w (u 3) < w (u 2) then swap 2 3 else 1 : Perm (Fin 4))) := rfl

theorem invariance_valuation_injectivity_and_permutation_symmetry_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (swap_last_two u) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
  rw [is_swap_composition_valuation_injectivity_and_permutation_symmetry]
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
  rw [pp_permutation_reindex, pp_permutation_reindex]
  simp [swap_apply_of_ne_of_ne, max_comm]

theorem invariance_valuation_injectivity_and_permutation_symmetry_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (sorted_index_map w u) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
  rw [is_conditional_swap]
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
  rw [pp_permutation_reindex, pp_permutation_reindex]
  split_ifs <;> simp [swap_apply_of_ne_of_ne, pp_symmetry_valuation_injectivity_and_permutation_symmetry D w hu 1 0,
    pp_symmetry_valuation_injectivity_and_permutation_symmetry D w hu 3 2]

theorem valuation_entry_le_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (i : Fin 4) :
    w (u i) ≤ norm_sup w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem pp_diag_zero_valuation_injectivity_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold pp derivative_ratio_valuation_dichotomy_main
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp

theorem pp_offdiag_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (i : Fin 4)
    (hi : w (u i) ≤ w (u 3)) (h23 : w (u 2) = w (u 3)) :
    pp D w u i 2 ≤ max (pp D w u i 3) (pp D w u 2 3) := by
  have hm : derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) = -derivative_ratio_valuation_dichotomy_main D (u 3 / u 2) := by
    rw [derivation_valuation_div D (hu 2) (hu 3), derivation_valuation_div D (hu 3) (hu 2)]; ring
  unfold pp
  rw [derivation_valuation_div_chain D (hu i) (hu 3) (hu 2), hm]
  simp only [div_eq_mul_inv, Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, h23]
  rcases le_total (w (derivative_ratio_valuation_dichotomy_main D (u 3 / u 2))) (w (derivative_ratio_valuation_dichotomy_main D (u i * (u 3)⁻¹))) with h | h
  · refine le_trans ?_ (le_max_left _ _)
    have : w (derivative_ratio_valuation_dichotomy_main D (u i * (u 3)⁻¹) + derivative_ratio_valuation_dichotomy_main D (u 3 * (u 2)⁻¹)) ≤ w (derivative_ratio_valuation_dichotomy_main D (u i * (u 3)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl (by simpa [div_eq_mul_inv] using h))
    gcongr
  · refine le_trans ?_ (le_max_right _ _)
    have : w (derivative_ratio_valuation_dichotomy_main D (u i * (u 3)⁻¹) + derivative_ratio_valuation_dichotomy_main D (u 3 * (u 2)⁻¹)) ≤ w (derivative_ratio_valuation_dichotomy_main D (u 3 * (u 2)⁻¹)) :=
      (Valuation.map_add _ _ _).trans (max_le (by simpa [div_eq_mul_inv] using h) le_rfl)
    gcongr

theorem max_pow_ratio_le_one {s Θ t : Γ} (ht : t < 1) (mf_height_exponent_bound : Θ ≤ t) (h_split_surjective : Θ ≤ s)
    (hs : s ≠ 0) : max (t ^ 7 * Θ ^ 4 / s ^ 3) (Θ ^ 7) ≤ 1 := by
  have h_defect_lower_bound : Θ ≤ 1 := mf_height_exponent_bound.trans ht.le
  refine max_le ?_ (pow_le_one₀ zero_le h_defect_lower_bound)
  have h_unit_valuation : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
  rw [div_le_iff₀ (zero_lt_iff.2 h_unit_valuation), one_mul]
  calc t ^ 7 * Θ ^ 4 ≤ 1 * Θ ^ 3 := by
        rw [pow_succ Θ 3, mul_comm (Θ ^ 3) Θ, ← mul_assoc]
        gcongr
        exact mul_le_one' (pow_le_one₀ zero_le ht.le) h_defect_lower_bound
    _ ≤ s ^ 3 := by rw [one_mul]; exact pow_le_pow_left₀ zero_le h_split_surjective 3

theorem pp_order_03_le_13 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (height_zero_one_bound : w (b 0) ≤ w (b 1)) (hL : w (lam D b) ≠ 0)
    (matrix_divisibility_implies_subspace_preservation : w (b 0 / b 1 * ratio_over_lam D b ^ 7) ≤ 1) : pp D w b 0 3 ≤ pp D w b 1 3 := by
  have hl : lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hz : derivative_ratio_valuation_dichotomy_main D (b 0 / b 3) = lam D b * (ratio_over_lam D b + 1) := by
    rw [derivation_valuation_div_chain D (hb 0) (hb 1) (hb 3)]
    have hl' : derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) ≠ 0 := hl
    unfold ratio_over_lam lam; rw [mul_add, mul_div_cancel₀ _ hl', mul_one]
  have key : w (b 0) * w (ratio_over_lam D b + 1) ^ 7 ≤ w (b 1) := by
    rcases le_or_gt (w (ratio_over_lam D b)) 1 with h | h
    · have : w (ratio_over_lam D b + 1) ≤ 1 :=
        (Valuation.map_add _ _ _).trans (max_le h (by rw [Valuation.map_one]))
      calc w (b 0) * w (ratio_over_lam D b + 1) ^ 7 ≤ w (b 0) * 1 := by
            gcongr; exact pow_le_one₀ zero_le this
        _ ≤ w (b 1) := by rw [mul_one]; exact height_zero_one_bound
    · have e : w (ratio_over_lam D b + 1) = w (ratio_over_lam D b) :=
        Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact h)
      have e2 : w (b 0) * w (ratio_over_lam D b) ^ 7 = w (b 0 / b 1 * ratio_over_lam D b ^ 7) * w (b 1) := by
        rw [← Valuation.map_pow, ← Valuation.map_mul, ← Valuation.map_mul]
        congr 1; field_simp [hb 1]
      rw [e, e2]
      calc w (b 0 / b 1 * ratio_over_lam D b ^ 7) * w (b 1) ≤ 1 * w (b 1) := by gcongr
        _ = w (b 1) := one_mul _
  unfold pp
  have l_ne_one : lam D b = derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) := rfl
  rw [hz, ← l_ne_one, mul_pow]
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  calc w (b 0) * w (b 3) * (w (lam D b) ^ 7 * w (ratio_over_lam D b + 1) ^ 7)
      = (w (b 0) * w (ratio_over_lam D b + 1) ^ 7) * (w (b 3) * w (lam D b) ^ 7) := by ac_rfl
    _ ≤ w (b 1) * (w (b 3) * w (lam D b) ^ 7) := by gcongr
    _ = w (b 1) * w (b 3) * w (lam D b) ^ 7 := by ac_rfl

theorem val_b2_eq_b3_from_sum {F : Type} [Field F] (w : Valuation F Γ) {b : Fin 4 → F}
    (hsum : ∑ i, b i = 0) (h23 : w (b 2) ≤ w (b 3)) (h3 : w (b 3) = norm_sup w b)
    (hs : w (b 0 + b 1) < norm_sup w b) : w (b 2) = w (b 3) := by
  refine le_antisymm h23 (not_lt.1 fun h => ?_)
  have e : b 2 + b 3 = -(b 0 + b 1) := by
    rw [Fin.sum_univ_four] at hsum; linear_combination hsum
  have := Valuation.map_add_eq_of_lt_right w h
  rw [e, Valuation.map_neg, h3] at this
  exact (ne_of_lt hs) this

theorem equals_pair_function_1_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (height_zero_one_bound : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = norm_sup w b) (hs : w (b 0 + b 1) < norm_sup w b) (hL : w (lam D b) ≠ 0)
    (matrix_divisibility_implies_subspace_preservation : w (b 0 / b 1 * ratio_over_lam D b ^ 7) ≤ 1) (hnn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w b < bounded_height_framework.valuation_dichotomy_main.pair_sup D w b) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w b = pp D w b 1 3 := by
  have h_log_sum_two_three := val_b2_eq_b3_from_sum w hsum h23 h3 hs
  have linear_relation := pp_order_03_le_13 D w hb height_zero_one_bound hL matrix_divisibility_implies_subspace_preservation
  have sum_ne_zero : w (b 0) ≤ w (b 3) := height_zero_one_bound.trans (h3 ▸ valuation_entry_le_max w b 1)
  have h13 : w (b 1) ≤ w (b 3) := h3 ▸ valuation_entry_le_max w b 1
  have h_pp_nonneg_2 := pp_offdiag_bound D w hb 0 sum_ne_zero h_log_sum_two_three
  have intersection_preserves_invariants := pp_offdiag_bound D w hb 1 h13 h_log_sum_two_three
  have cross_term_matrix := pp_symmetry_valuation_injectivity_and_permutation_symmetry D w hb
  have h_u0_u1_ne_zero : pp D w b 0 1 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w b := le_max_left _ _
  have u_sum_ne_zero : pp D w b 2 3 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w b := le_max_right _ _
  set X := pp D w b 1 3
  have all : ∀ i j, pp D w b i j ≤ max X (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w b) := by
    intro i j
    have A := le_trans h_u0_u1_ne_zero (le_max_right X (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w b))
    have B := le_trans u_sum_ne_zero (le_max_right X (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w b))
    have C := le_trans linear_relation (le_max_left X (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w b))
    have E := h_pp_nonneg_2.trans (max_le_max linear_relation u_sum_ne_zero)
    have G := intersection_preserves_invariants.trans (max_le_max (le_refl X) u_sum_ne_zero)
    have H := le_max_left X (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w b)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, pp_diag_zero_valuation_injectivity_and_permutation_symmetry D w hb]
    · exact zero_le
    · exact A
    · exact E
    · exact C
    · rw [cross_term_matrix]; exact A
    · exact zero_le
    · exact G
    · exact H
    · rw [cross_term_matrix]; exact E
    · rw [cross_term_matrix]; exact G
    · exact zero_le
    · exact B
    · rw [cross_term_matrix]; exact C
    · rw [cross_term_matrix]; exact H
    · rw [cross_term_matrix]; exact B
    · exact zero_le
  have hle : bounded_height_framework.valuation_dichotomy_main.pair_sup D w b ≤ max X (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w b) := Finset.sup_le fun c _ => all c.1 c.2
  have independent_on_Z : X ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w b :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w b c.1 c.2) (Finset.mem_univ (1, 3))
  refine le_antisymm ?_ independent_on_Z
  rcases le_total X (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w b) with h | h
  · rw [max_eq_right h] at hle; exact absurd (lt_of_lt_of_le hnn hle) (lt_irrefl _)
  · rwa [max_eq_left h] at hle

theorem eq_val_ratio {F : Type} [Field F] (w : Valuation F Γ) {b : Fin 4 → F}
    (height_zero_one_bound : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3)) (h3 : w (b 3) = norm_sup w b) :
    min_pair_ratio w b = w (b 1 / b 3) := by
  unfold min_pair_ratio
  rw [max_eq_right height_zero_one_bound, max_eq_right h23,
    min_eq_left (h3 ▸ valuation_entry_le_max w b 1), ← h3, Valuation.map_div]

theorem pp_13_eq_val_ratio_lam {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (h3 : w (b 3) = norm_sup w b) : pp D w b 1 3 = w (b 1 / b 3 * lam D b ^ 7) := by
  unfold pp lam
  rw [← h3, ← Valuation.map_pow, ← Valuation.map_div]
  congr 1
  field_simp [hb 3]

theorem case_split_valuation_injectivity_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (height_zero_one_bound : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = norm_sup w b) (hs : w (b 0 + b 1) < norm_sup w b) (hL : w (lam D b) ≠ 0)
    (matrix_divisibility_implies_subspace_preservation : w (b 0 / b 1 * ratio_over_lam D b ^ 7) ≤ 1) (hnn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w b < bounded_height_framework.valuation_dichotomy_main.pair_sup D w b)
    (analytic_approx : ¬ witt_congruence_pair D w b → bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ b = (min_pair_ratio w b * bounded_height_framework.valuation_dichotomy_main.pair_sup D w b) ^ 14)
    (iterated_tower_bounds_2 : witt_congruence_pair D w b → bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ b = (min_pair_ratio w b * bounded_height_framework.valuation_dichotomy_main.pair_sup D w b) ^ 6 * bounded_height_framework.valuation_dichotomy_main.case_bound D w δ b ^ 8) :
    if w (b 0 + b 1) < w (b 1) then
      bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ b * w (b 1 / b 3) ^ 28 = w (b 1 * sum_ratio_term D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
    else bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ b = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  have hl : lam D b ≠ 0 := (Valuation.ne_zero_iff _).1 hL
  have hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D w b = w (b 1 / b 3 * lam D b ^ 7) := by
    rw [equals_pair_function_1_3 D w hb hsum height_zero_one_bound h23 h3 hs hL matrix_divisibility_implies_subspace_preservation hnn,
      pp_13_eq_val_ratio_lam D w hb h3]
  have eval2_homogeneous_scaling_compatible_embedding_lifting := eq_val_ratio w height_zero_one_bound h23 h3
  have h_last_intro_2 : witt_congruence_pair D w b ↔ w (b 0 + b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [iterated_tower_bounds_2 (h_last_intro_2.2 hc), eval2_homogeneous_scaling_compatible_embedding_lifting, hep]
    have h_upper_unipotent_apply : w (b 0) = w (b 1) := by
      refine le_antisymm height_zero_one_bound (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have h_log_sum_two_three := val_b2_eq_b3_from_sum w hsum h23 h3 hs
    have hjs : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ b = w (b 1 * b 1 * b 3 * b 3 * sum_ratio_term D δ b ^ 7 * b 3 ^ 3) := by
      unfold bounded_height_framework.valuation_dichotomy_main.case_bound
      rw [if_pos (h_last_intro_2.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, h_upper_unipotent_apply, h_log_sum_two_three]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn : ¬ witt_congruence_pair D w b := fun h => hc (h_last_intro_2.1 h)
    rw [analytic_approx hn, eval2_homogeneous_scaling_compatible_embedding_lifting, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring

theorem val_ordering {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (sorted_index_map w u 0) ≤ w (sorted_index_map w u 1) ∧ w (sorted_index_map w u 2) ≤ w (sorted_index_map w u 3) := by
  unfold sorted_index_map
  split_ifs with h1 h2 h2 <;> simp only [Function.comp, Perm.coe_one, id,
      swap_apply_left, swap_apply_right, swap_apply_of_ne_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true] <;> refine ⟨?_, ?_⟩ <;>
    first | exact le_of_lt ‹_› | exact not_lt.1 ‹_›

theorem sum_preserved {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sorted_index_map w u 0 + sorted_index_map w u 1 = u 0 + u 1 := by
  unfold sorted_index_map
  split_ifs <;> simp [swap_apply_of_ne_of_ne, add_comm]

theorem lam_neg_of {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) :
    lam D (swap_last_two b) = -lam D b := by
  show derivative_ratio_valuation_dichotomy_main D (b 3 / b 1) = -derivative_ratio_valuation_dichotomy_main D (b 1 / b 3)
  rw [derivation_valuation_div D (hb 3) (hb 1), derivation_valuation_div D (hb 1) (hb 3)]; ring

theorem main_implication_valuation_injectivity_and_permutation_symmetry : bounded_by_power_set → type_c fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F) (Θ : Γ),
    w 2 < 1 → approximation_sequence 2 w δ → q_add_mul_structure w δ q → main_arithmetic_geometry_results D w δ q u → bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u →
    w (u 0 + u 1) < norm_sup w u → w (lam D (sorted_index_map w u)) ≠ 0 → Θ ≠ 0 → Θ ≤ w 2 →
    (∀ b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)], w (b 3) = norm_sup w b → Θ ≤ w (b 1 / b 3) ∧
      w ((b 0 + b 1) / b 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
      w (b 0 / b 1 * ratio_over_lam D b ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (b 1 / b 3) ^ 3) (Θ ^ 7)) →
    ∀ b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)], w (b 3) = norm_sup w b →
      if w (b 0 + b 1) < w (b 1) then
        bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u * w (b 1 / b 3) ^ 28 = w (b 1 * sum_ratio_term D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
      else bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  intro G K F _ _ _ _ _ D u hu w δ q Θ h2 hap h_coeff_product ideal_restriction_norm_bound hnn hs l_pos _ mf_height_exponent_bound nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat b main_result_assembled_ultrametric_germ_davenport h3
  have hsy := (G.1.2.1 K F D u hu w δ q h2 hap h_coeff_product).2.1
  have kernel_nonzero_3 := hu.ne
  obtain ⟨c1, -, matrix_divisibility_implies_subspace_preservation⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat b main_result_assembled_ultrametric_germ_davenport h3
  have main_result_assembled : b = sorted_index_map w u ∨ b = swap_last_two (sorted_index_map w u) := by simpa using main_result_assembled_ultrametric_germ_davenport
  obtain ⟨σ, h_sigma_bound_2, height_zero_one_bound, h23, quadratic_form_bound_by_rank, h_good_structure_bound, h_dot_product_nonneg_2⟩ : ∃ σ : Perm (Fin 4), b = u ∘ σ ∧
      w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (b 0 + b 1) < norm_sup w u ∧ w (lam D b) ≠ 0 ∧
      bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w b = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
    have group_action_jet_smoothness := val_ordering w u
    rcases main_result_assembled with h | h <;> rw [h]
    · exact ⟨_, is_conditional_swap w u, group_action_jet_smoothness.1, group_action_jet_smoothness.2, by rw [sum_preserved]; exact hs,
        l_pos, invariance_valuation_injectivity_and_permutation_symmetry_3 D w kernel_nonzero_3⟩
    · have hsn : ∀ i, sorted_index_map w u i ≠ 0 := by
        rw [is_conditional_swap]; exact fun i => kernel_nonzero_3 _
      have hss : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (sorted_index_map w u) := by
        rw [is_conditional_swap]; exact nonarchimedean_4perm_invariance_v2 hu _
      have e : swap_last_two (sorted_index_map w u) 0 + swap_last_two (sorted_index_map w u) 1 = -(sorted_index_map w u 0 + sorted_index_map w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show sorted_index_map w u 2 + sorted_index_map w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin 4), sorted_index_map w u = u ∘ π := ⟨_, is_conditional_swap w u⟩
      refine ⟨π * (swap 0 2 * swap 1 3), by rw [is_swap_composition_valuation_injectivity_and_permutation_symmetry, hπ]; rfl, group_action_jet_smoothness.2, group_action_jet_smoothness.1,
        ?_, ?_, ?_⟩
      · rw [e, Valuation.map_neg, sum_preserved]; exact hs
      · rw [lam_neg_of D hsn, Valuation.map_neg]; exact l_pos
      · rw [invariance_valuation_injectivity_and_permutation_symmetry_2, invariance_valuation_injectivity_and_permutation_symmetry_3 D w kernel_nonzero_3]
  subst h_sigma_bound_2
  have hbs : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) := nonarchimedean_4perm_invariance_v2 hu σ
  have hb := hbs.ne
  have h_norm_bound_12 : main_arithmetic_geometry_results D w δ q (u ∘ σ) := relation_4perm_invariance hsy ideal_restriction_norm_bound σ
  have hnn' : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ σ) := by
    rw [h_dot_product_nonneg_2, perm_invariance_valuation_injectivity_and_permutation_symmetry]; exact hnn
  have T := G.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap h_coeff_product h_norm_bound_12 hnn'
  have hs0 : w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (hb 1) (hb 3))
  have avg_point_eq := matrix_divisibility_implies_subspace_preservation.trans (max_pow_ratio_le_one h2 mf_height_exponent_bound c1 hs0)
  have := case_split_valuation_injectivity_and_permutation_symmetry D w δ hb hbs.eq height_zero_one_bound h23 h3
    (by rw [valuation_4perm_symmetry]; exact quadratic_form_bound_by_rank) h_good_structure_bound avg_point_eq hnn' (fun h => (T.2.1 h).2)
    (fun h => (T.2.2 h).1)
  rwa [hsy σ] at this

def embed_lex_zero : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem embed_lex_zero_spec (a : Multiplicative (ℝ ×ₗ ℤ)) :
    embed_lex_zero (a : Γ) = ((Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd a)).1, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem embed_lex_zero_properties (x : Γ) (hx : x ≠ 0) :
    embed_lex_zero x ≠ 0 ∧ log_cubed_bound (embed_lex_zero x) = log_cubed_bound x ∧
      valuation_int_part (embed_lex_zero x) = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
    rw [embed_lex_zero_spec]
    refine ⟨WithZero.coe_ne_zero, ?_, ?_⟩
    · unfold log_cubed_bound
      rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe,
        WithZero.unzero_coe]
      rfl
    · unfold valuation_int_part
      rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
      simp

theorem fixed_point_of_zero_grade (x : Γ) (hx : valuation_int_part x = 0) : embed_lex_zero x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact map_zero _
  | coe a =>
    unfold valuation_int_part at hx
    rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe, neg_eq_zero] at hx
    rw [embed_lex_zero_spec]
    congr 1
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    simp only [toAdd_ofAdd, ofLex_toLex]
    exact Prod.ext rfl hx.symm

theorem embed_lex_zero_is_monotone : Monotone embed_lex_zero := by
  intro x y h
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_le
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  obtain ⟨hx1, hx2, hx3⟩ := embed_lex_zero_properties x hx
  obtain ⟨hy1, hy2, h_recursion_snd⟩ := embed_lex_zero_properties y hy
  exact valuation_map_injective_on_kernel hx1 hy1 hx3 h_recursion_snd (by rw [hx2, hy2]; exact valuation_map_monotone_valuation_map_and_derivation_transfer hx h)

theorem commutes_with_step {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) :
    embed_lex_zero (S.w d g) = S.base_valuation g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h0 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨hr, hlg, specialized_chart_implication⟩ := embed_lex_zero_properties _ h1
  apply le_antisymm
  · exact valuation_map_injective_on_kernel hr h0 specialized_chart_implication (S.valuation_int_zero g) (by rw [hlg, S.size])
  · exact valuation_map_injective_on_kernel h0 hr (S.valuation_int_zero g) specialized_chart_implication (by rw [hlg, S.size])

theorem derivation_neg_inv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : derivative_ratio_valuation_dichotomy_main D g⁻¹ = -derivative_ratio_valuation_dichotomy_main D g := by
  by_cases hg : g = 0
  · simp [derivative_ratio_valuation_dichotomy_main, hg]
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem valuation_symmetry_seventh_power_valuation_injectivity_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (g h : F) :
    v (g * h * derivative_ratio_valuation_dichotomy_main D (g / h) ^ 7) = v (h * g * derivative_ratio_valuation_dichotomy_main D (h / g) ^ 7) := by
  rw [← inv_div g h, derivation_neg_inv, Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm g h]

theorem equals_max_sorted {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (height_zero_one_bound : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3)) :
    norm_sup w b = max (w (b 1)) (w (b 3)) := by
  unfold norm_sup
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact le_max_of_le_left height_zero_one_bound
    · exact le_max_left _ _
    · exact le_max_of_le_right h23
    · exact le_max_right _ _
  · exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))
      (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3))

theorem rearrangement_properties {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    (∀ i, ∃ j, sorted_index_map w u i = u j) ∧
    (sorted_index_map w u 0 + sorted_index_map w u 1 = u 0 + u 1 ∧ sorted_index_map w u 2 + sorted_index_map w u 3 = u 2 + u 3) ∧
    (∀ v : Valuation F Γ,
      v (sorted_index_map w u 0 * sorted_index_map w u 1 * derivative_ratio_valuation_dichotomy_main D (sorted_index_map w u 0 / sorted_index_map w u 1) ^ 7) =
        v (u 0 * u 1 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 7) ∧
      v (sorted_index_map w u 2 * sorted_index_map w u 3 * derivative_ratio_valuation_dichotomy_main D (sorted_index_map w u 2 / sorted_index_map w u 3) ^ 7) =
        v (u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7)) ∧
    w (sorted_index_map w u 0) ≤ w (sorted_index_map w u 1) ∧ w (sorted_index_map w u 2) ≤ w (sorted_index_map w u 3) := by
  unfold sorted_index_map
  split_ifs with h1 h2 h2
  all_goals simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_def]
  all_goals norm_num
  · exact ⟨⟨add_comm _ _, add_comm _ _⟩,
      fun v => ⟨by simpa using valuation_symmetry_seventh_power_valuation_injectivity_and_permutation_symmetry D v (u 1) (u 0),
      by simpa using valuation_symmetry_seventh_power_valuation_injectivity_and_permutation_symmetry D v (u 3) (u 2)⟩, h1.le, h2.le⟩
  · exact ⟨add_comm _ _, fun v => by simpa using valuation_symmetry_seventh_power_valuation_injectivity_and_permutation_symmetry D v (u 1) (u 0), h1.le,
      not_lt.mp h2⟩
  · exact ⟨add_comm _ _, fun v => by simpa using valuation_symmetry_seventh_power_valuation_injectivity_and_permutation_symmetry D v (u 3) (u 2),
      not_lt.mp h1, h2.le⟩
  · exact ⟨not_lt.mp h1, not_lt.mp h2⟩

theorem pow_succ_lt_one {a : Γ} (h : a < 1) (n : ℕ) : a ^ (n + 1) < 1 := by
  rw [pow_succ']
  exact mul_lt_of_lt_of_le_one h (Right.pow_le_one_of_le h.le)

theorem strict_valuation_inequalities {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (Θ : Γ)
    (hsum : b 0 + b 1 + b 2 + b 3 = 0) (h0 : b 0 ≠ 0) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hl : lam D b ≠ 0) (height_zero_one_bound : v (b 0) ≤ v (b 1)) (h13 : v (b 1) ≤ v (b 3))
    (h2 : v 2 < 1) (hΘ : Θ ≠ 0) (mf_height_exponent_bound : Θ ≤ v 2) (c1 : Θ ≤ v (b 1 / b 3))
    (c2 : v ((b 0 + b 1) / b 3) ^ 7 ≤ max (v 2 ^ 7 * Θ ^ 4) (Θ ^ 7))
    (matrix_divisibility_implies_subspace_preservation : v (b 0 / b 1 * ratio_over_lam D b ^ 7) ≤ max (v 2 ^ 7 * Θ ^ 4 / v (b 1 / b 3) ^ 3) (Θ ^ 7)) :
    v (b 0 + b 1) < v (b 3) ∧
    v (b 0 * b 1 * derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) ^ 7) < v (b 1 * b 3 * derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) ^ 7) ∧
    v (b 2 * b 3 * derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) ^ 7) < v (b 1 * b 3 * derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) ^ 7) := by
  have linear_le_tower : derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) ≠ 0 := hl
  have h_projection : 0 < v (b 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h3)
  have busemann_bundle_factor : 0 < Θ := zero_lt_iff.mpr hΘ
  have h_defect_lower_bound : Θ < 1 := lt_of_le_of_lt mf_height_exponent_bound h2
  have hM : max (v 2 ^ 7 * Θ ^ 4) (Θ ^ 7) < Θ := by
    apply max_lt
    · have : v 2 ^ 7 * Θ ^ 3 < 1 := mul_lt_of_lt_of_le_one (pow_succ_lt_one h2 6)
        (Right.pow_le_one_of_le h_defect_lower_bound.le)
      calc v 2 ^ 7 * Θ ^ 4 = v 2 ^ 7 * Θ ^ 3 * Θ := by rw [pow_succ Θ 3, mul_assoc]
        _ < Θ := mul_lt_of_lt_one_left busemann_bundle_factor this
    · calc Θ ^ 7 = Θ ^ 6 * Θ := pow_succ Θ 6
        _ < Θ := mul_lt_of_lt_one_left busemann_bundle_factor (pow_succ_lt_one h_defect_lower_bound 5)
  have he : v ((b 0 + b 1) / b 3) < 1 := by
    by_contra hcon
    have := one_le_pow₀ (n := 7) (not_lt.mp hcon)
    exact lt_irrefl (1 : Γ) (lt_of_le_of_lt (this.trans c2) (hM.trans h_defect_lower_bound))
  have hA : v (b 0 + b 1) < v (b 3) := by
    have : v (b 0 + b 1) = v ((b 0 + b 1) / b 3) * v (b 3) := by
      rw [← Valuation.map_mul, div_mul_cancel₀ _ h3]
    rw [this]
    exact mul_lt_of_lt_one_left h_projection he
  have hX1 : v (b 1 / b 3) ≤ 1 := by rw [map_div₀]; exact (div_le_one₀ h_projection).mpr h13
  have h_pos_x : 0 < v (b 1 / b 3) := lt_of_lt_of_le busemann_bundle_factor c1
  have hrX : v (b 0 / b 1 * ratio_over_lam D b ^ 7) * v (b 1 / b 3) < 1 := by
    rcases le_max_iff.mp matrix_divisibility_implies_subspace_preservation with hr | hr
    · have h_x_cubed_le : 0 < v (b 1 / b 3) ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ h_pos_x.ne')
      have hX2 : 0 < v (b 1 / b 3) ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ h_pos_x.ne')
      have product_le_c_m_sq_both_le_m : v (b 0 / b 1 * ratio_over_lam D b ^ 7) * v (b 1 / b 3) ^ 3 ≤ v 2 ^ 7 * Θ ^ 4 :=
        (le_div_iff₀ h_x_cubed_le).mp hr
      have product_le_c_m_sq_one_le_cm : v 2 ^ 7 * Θ ^ 4 < v (b 1 / b 3) ^ 2 := by
        have : v 2 ^ 7 * Θ ^ 2 < 1 := mul_lt_of_lt_of_le_one (pow_succ_lt_one h2 6)
          (Right.pow_le_one_of_le h_defect_lower_bound.le)
        calc v 2 ^ 7 * Θ ^ 4 = v 2 ^ 7 * Θ ^ 2 * Θ ^ 2 := by rw [mul_assoc, ← pow_add]
          _ < Θ ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hΘ)) this
          _ ≤ v (b 1 / b 3) ^ 2 := pow_le_pow_left' c1 2
      have product_le_c_m_sq_one_le_cm_sym : v (b 0 / b 1 * ratio_over_lam D b ^ 7) * v (b 1 / b 3) * v (b 1 / b 3) ^ 2 <
          1 * v (b 1 / b 3) ^ 2 := by
        rw [one_mul, mul_assoc, ← pow_succ']
        exact lt_of_le_of_lt product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm
      exact lt_of_mul_lt_mul_right' product_le_c_m_sq_one_le_cm_sym
    · calc v (b 0 / b 1 * ratio_over_lam D b ^ 7) * v (b 1 / b 3) ≤ Θ ^ 7 * 1 := mul_le_mul' hr hX1
        _ < 1 := by rw [mul_one]; exact pow_succ_lt_one h_defect_lower_bound 6
  have h_kronecker_eq_3 : 0 < v (b 1 * b 3 * derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) ^ 7) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ linear_le_tower)
  refine ⟨hA, ?_, ?_⟩
  · have e : b 0 * b 1 * derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) ^ 7 =
        (b 0 / b 1 * ratio_over_lam D b ^ 7 * (b 1 / b 3)) * (b 1 * b 3 * derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) ^ 7) := by
      unfold ratio_over_lam lam
      field_simp
    rw [e, Valuation.map_mul v _ (b 1 * b 3 * derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) ^ 7),
      Valuation.map_mul v (b 0 / b 1 * ratio_over_lam D b ^ 7) (b 1 / b 3)]
    exact mul_lt_of_lt_one_left h_kronecker_eq_3 hrX
  have hb2 : b 2 = -(b 0 + b 1) + -b 3 := by linear_combination hsum
  have global_presentation_existence_conjecture_trivial : v (b 2) = v (b 3) := by
    rw [hb2, Valuation.map_add_eq_of_lt_right v
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact hA), Valuation.map_neg]
  have left_factor_ne_zero : b 2 ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at global_presentation_existence_conjecture_trivial
    exact h3 ((Valuation.zero_iff v).1 global_presentation_existence_conjecture_trivial.symm)
  have hD : D (b 2 / b 3) =
      -(b 0 / b 3 * derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) + (b 0 + b 1) / b 3 * derivative_ratio_valuation_dichotomy_main D (b 1 / b 3)) := by
    have e1 : b 2 / b 3 = -(b 0 / b 1 * (b 1 / b 3)) - b 1 / b 3 - 1 := by
      rw [hb2]; field_simp; ring
    rw [e1, map_sub, map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero]
    unfold derivative_ratio_valuation_dichotomy_main
    simp only [smul_eq_mul]
    field_simp
    ring
  have hΛ : 0 < v (lam D b) ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl))
  have card_prod_le_nb : 0 < v (b 1 / b 3) * v (lam D b) ^ 7 :=
    zero_lt_iff.mpr (mul_ne_zero h_pos_x.ne' (pow_ne_zero _ ((Valuation.ne_zero_iff v).2 hl)))
  have h_discr_lt_one : v (D (b 2 / b 3)) ^ 7 < v (b 1 / b 3) * v (lam D b) ^ 7 := by
    rw [hD, Valuation.map_neg]
    rcases le_max_iff.mp (Valuation.map_add v (b 0 / b 3 * derivative_ratio_valuation_dichotomy_main D (b 0 / b 1))
      ((b 0 + b 1) / b 3 * derivative_ratio_valuation_dichotomy_main D (b 1 / b 3))) with h | h
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      have key : (b 0 / b 3 * derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) ^ 7 = ((b 0 / b 1) ^ 6 * (b 1 / b 3) ^ 5) *
          ((b 0 / b 1 * ratio_over_lam D b ^ 7) * (b 1 / b 3)) * (b 1 / b 3 * lam D b ^ 7) := by
        unfold ratio_over_lam
        field_simp
      have hq : v (b 0 / b 1) ≤ 1 := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 h1))).mpr height_zero_one_bound
      rw [← Valuation.map_pow, key, Valuation.map_mul v (_ * _) (b 1 / b 3 * lam D b ^ 7),
        Valuation.map_mul v ((b 0 / b 1) ^ 6 * (b 1 / b 3) ^ 5) _,
        Valuation.map_mul v (b 1 / b 3) (lam D b ^ 7), Valuation.map_pow v (lam D b),
        Valuation.map_mul v (b 0 / b 1 * ratio_over_lam D b ^ 7) (b 1 / b 3)]
      apply mul_lt_of_lt_one_left card_prod_le_nb
      rw [mul_comm]
      refine mul_lt_of_lt_of_le_one hrX ?_
      rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
      exact mul_le_one' (Right.pow_le_one_of_le hq) (Right.pow_le_one_of_le hX1)
    · refine lt_of_le_of_lt (pow_le_pow_left' h 7) ?_
      rw [Valuation.map_mul, mul_pow]
      exact MulPosStrictMono.mul_lt_mul_of_pos_right hΛ
        (lt_of_le_of_lt c2 (lt_of_lt_of_le hM c1))
  have e2 : b 2 * b 3 * derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) ^ 7 = (b 3 / b 2) ^ 6 * (D (b 2 / b 3) ^ 7 * b 3 ^ 2) := by
    unfold derivative_ratio_valuation_dichotomy_main
    field_simp
  have ratio_bilinear_derivation_difference : b 1 * b 3 * derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) ^ 7 = (b 1 / b 3 * lam D b ^ 7) * b 3 ^ 2 := by
    unfold lam
    field_simp
  have h32 : v (b 3 / b 2) = 1 := by rw [map_div₀, global_presentation_existence_conjecture_trivial, div_self h_projection.ne']
  rw [e2, ratio_bilinear_derivation_difference, Valuation.map_mul v ((b 3 / b 2) ^ 6), Valuation.map_pow v (b 3 / b 2), h32, one_pow,
    one_mul, Valuation.map_mul, Valuation.map_mul v (b 1 / b 3 * lam D b ^ 7),
    Valuation.map_pow v (D (b 2 / b 3)), Valuation.map_mul v (b 1 / b 3),
    Valuation.map_pow v (lam D b)]
  exact MulPosStrictMono.mul_lt_mul_of_pos_right
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).2 (pow_ne_zero 2 h3))) h_discr_lt_one

theorem each_valuation_le {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (j : Fin 4) : w (u j) ≤ norm_sup w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)

theorem lower_lt_upper_when_strict {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0) (i j : Fin 4)
    (height_zero_one_bound : w (u 0 * u 1 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 7) < w (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7))
    (h23 : w (u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7) < w (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7)) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
  have hA : 0 < norm_sup w u := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).2 (kernel_nonzero_3 0)))
    (each_valuation_le w u 0)
  have hinv : 0 < (norm_sup w u ^ 2)⁻¹ := zero_lt_iff.mpr (inv_ne_zero (pow_ne_zero 2 hA.ne'))
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm bounded_height_framework.valuation_dichotomy_main.pair_sup
  refine lt_of_lt_of_le ?_
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
  apply max_lt
  · simp only [pp]
    rw [div_eq_mul_inv _ (norm_sup w u ^ 2), div_eq_mul_inv _ (norm_sup w u ^ 2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv height_zero_one_bound
  · simp only [pp]
    rw [div_eq_mul_inv _ (norm_sup w u ^ 2), div_eq_mul_inv _ (norm_sup w u ^ 2)]
    exact MulPosStrictMono.mul_lt_mul_of_pos_right hinv h23

theorem main_inequality_under_one_condition {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (L Θ : Γ) (hL : L ≠ 0) (hΘ : Θ ≠ 0)
    (h_int_part_zero : valuation_int_part Θ = 0) (h2 : Θ ≤ S.base_valuation 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.base_valuation (u 0 + u 1) < norm_sup S.base_valuation u ∧ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u := by
  obtain ⟨is_homogeneous, -, one_le_h, h_coeff_vanishes_4⟩ := h1
  obtain ⟨opaque_X_property_from_group_data, ⟨quad_eq_three_q, h_s2_le⟩, hP, h_kr_delta_bound, h_lc_index_le_m⟩ := rearrangement_properties D (S.w d) u
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  have l_ne_one : lam D (sorted_index_map (S.w d) u) ≠ 0 := fun h => hL (by rw [← is_homogeneous, h, Valuation.map_zero])
  have linear_le_tower : lam D (swap_last_two (sorted_index_map (S.w d) u)) ≠ 0 := by
    have e : lam D (swap_last_two (sorted_index_map (S.w d) u)) = -lam D (sorted_index_map (S.w d) u) := by
      unfold lam
      rw [← derivation_neg_inv, inv_div]
      rfl
    rw [e]
    exact neg_ne_zero.mpr l_ne_one
  have hsum' : sorted_index_map (S.w d) u 0 + sorted_index_map (S.w d) u 1 + sorted_index_map (S.w d) u 2 + sorted_index_map (S.w d) u 3 = 0 := by
    rw [add_assoc (sorted_index_map (S.w d) u 0 + sorted_index_map (S.w d) u 1), quad_eq_three_q, h_s2_le, ← add_assoc]
    exact hsum
  have key : ∀ b : Fin 4 → F, (∀ i, ∃ j, b i = u j) → lam D b ≠ 0 →
      b 0 + b 1 + b 2 + b 3 = 0 → S.w d (b 0) ≤ S.w d (b 1) → S.w d (b 3) = norm_sup (S.w d) b →
      single_map_equivalence_data D (S.w d) (S.δ d) b Θ →
      S.base_valuation (b 0 + b 1) < S.base_valuation (b 3) ∧
      S.base_valuation (b 0 * b 1 * derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) ^ 7) < S.base_valuation (b 1 * b 3 * derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) ^ 7) ∧
      S.base_valuation (b 2 * b 3 * derivative_ratio_valuation_dichotomy_main D (b 2 / b 3) ^ 7) < S.base_valuation (b 1 * b 3 * derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) ^ 7) := by
    intro b hbu hl hbs height_zero_one_bound h3 hH
    obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, -, -⟩ := hH h3
    have b_ne_zero_x : ∀ i, b i ≠ 0 := fun i => by
      obtain ⟨j, hj⟩ := hbu i
      rw [hj]
      exact kernel_nonzero_3 j
    have h13 : S.w d (b 1) ≤ S.w d (b 3) := h3 ▸ each_valuation_le (S.w d) b 1
    have h_card_bound_7 := embed_lex_zero_is_monotone c1
    have s2_computable := embed_lex_zero_is_monotone c2
    have avg_point_eq := embed_lex_zero_is_monotone matrix_divisibility_implies_subspace_preservation
    simp only [map_pow, map_mul, map_div₀, embed_lex_zero_is_monotone.map_max,
      fixed_point_of_zero_grade Θ h_int_part_zero, commutes_with_step] at h_card_bound_7 s2_computable avg_point_eq
    exact strict_valuation_inequalities D S.base_valuation b Θ hbs (b_ne_zero_x 0) (b_ne_zero_x 1) (b_ne_zero_x 3) hl
      (derivation_weight_monotone_valuation_map_and_derivation_transfer S d height_zero_one_bound) (derivation_weight_monotone_valuation_map_and_derivation_transfer S d h13) exists_lift_with_decomposition hΘ h2
      (by simpa only [map_div₀] using h_card_bound_7) (by simpa only [map_pow, map_mul, map_div₀] using s2_computable)
      (by simpa only [map_pow, map_mul, map_div₀] using avg_point_eq)
  rcases le_total (S.w d (sorted_index_map (S.w d) u 1)) (S.w d (sorted_index_map (S.w d) u 3)) with hc | hc
  · obtain ⟨product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, product_le_c_m_sq_one_le_cm_sym⟩ := key (sorted_index_map (S.w d) u) opaque_X_property_from_group_data l_ne_one hsum' h_kr_delta_bound
      (by rw [equals_max_sorted (S.w d) _ h_kr_delta_bound h_lc_index_le_m, max_eq_right hc]) (one_le_h)
    obtain ⟨i, hi⟩ := opaque_X_property_from_group_data 1
    obtain ⟨j, hj⟩ := opaque_X_property_from_group_data 3
    refine ⟨?_, ?_⟩
    · rw [← quad_eq_three_q]
      exact lt_of_lt_of_le product_le_c_m_sq_both_le_m (hj ▸ each_valuation_le S.base_valuation u j)
    · apply lower_lt_upper_when_strict D S.base_valuation u kernel_nonzero_3 i j
      · rw [← (hP S.base_valuation).1, ← hi, ← hj]
        exact product_le_c_m_sq_one_le_cm
      · rw [← (hP S.base_valuation).2, ← hi, ← hj]
        exact product_le_c_m_sq_one_le_cm_sym
  · have hnA : norm_sup (S.w d) (swap_last_two (sorted_index_map (S.w d) u)) =
        max (S.w d (sorted_index_map (S.w d) u 3)) (S.w d (sorted_index_map (S.w d) u 1)) :=
      equals_max_sorted (S.w d) (swap_last_two (sorted_index_map (S.w d) u)) h_lc_index_le_m h_kr_delta_bound
    have hbu : ∀ i, ∃ j, swap_last_two (sorted_index_map (S.w d) u) i = u j := by
      intro i
      fin_cases i
      · exact opaque_X_property_from_group_data 2
      · exact opaque_X_property_from_group_data 3
      · exact opaque_X_property_from_group_data 0
      · exact opaque_X_property_from_group_data 1
    obtain ⟨product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, product_le_c_m_sq_one_le_cm_sym⟩ := key (swap_last_two (sorted_index_map (S.w d) u)) hbu linear_le_tower
      (by
        change sorted_index_map (S.w d) u 2 + sorted_index_map (S.w d) u 3 + sorted_index_map (S.w d) u 0 + sorted_index_map (S.w d) u 1 = 0
        rw [← hsum']
        ring)
      h_lc_index_le_m (by rw [hnA, max_eq_right hc]; rfl) h_coeff_vanishes_4
    change S.base_valuation (sorted_index_map (S.w d) u 2 + sorted_index_map (S.w d) u 3) < S.base_valuation (sorted_index_map (S.w d) u 1) at product_le_c_m_sq_both_le_m
    change S.base_valuation (sorted_index_map (S.w d) u 2 * sorted_index_map (S.w d) u 3 * derivative_ratio_valuation_dichotomy_main D (sorted_index_map (S.w d) u 2 / sorted_index_map (S.w d) u 3) ^ 7) <
      S.base_valuation (sorted_index_map (S.w d) u 3 * sorted_index_map (S.w d) u 1 * derivative_ratio_valuation_dichotomy_main D (sorted_index_map (S.w d) u 3 / sorted_index_map (S.w d) u 1) ^ 7) at product_le_c_m_sq_one_le_cm
    change S.base_valuation (sorted_index_map (S.w d) u 0 * sorted_index_map (S.w d) u 1 * derivative_ratio_valuation_dichotomy_main D (sorted_index_map (S.w d) u 0 / sorted_index_map (S.w d) u 1) ^ 7) <
      S.base_valuation (sorted_index_map (S.w d) u 3 * sorted_index_map (S.w d) u 1 * derivative_ratio_valuation_dichotomy_main D (sorted_index_map (S.w d) u 3 / sorted_index_map (S.w d) u 1) ^ 7) at product_le_c_m_sq_one_le_cm_sym
    obtain ⟨i, hi⟩ := opaque_X_property_from_group_data 3
    obtain ⟨j, hj⟩ := opaque_X_property_from_group_data 1
    refine ⟨?_, ?_⟩
    · have e : u 0 + u 1 = -(sorted_index_map (S.w d) u 2 + sorted_index_map (S.w d) u 3) := by
        rw [h_s2_le]
        linear_combination hsum
      rw [e, Valuation.map_neg]
      exact lt_of_lt_of_le product_le_c_m_sq_both_le_m (hj ▸ each_valuation_le S.base_valuation u j)
    · apply lower_lt_upper_when_strict D S.base_valuation u kernel_nonzero_3 i j
      · rw [← (hP S.base_valuation).1, ← hi, ← hj]
        exact product_le_c_m_sq_one_le_cm_sym
      · rw [← (hP S.base_valuation).2, ← hi, ← hj]
        exact product_le_c_m_sq_one_le_cm

theorem main_result_generalized : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, min_pair_ratio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → valuation_int_part L = 0 → Θ ≠ 0 → valuation_int_part Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).base_valuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).base_valuation (u 0 + u 1) < norm_sup (C.S y).base_valuation u ∧ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S y).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S y).base_valuation u := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := sub_equiv_inductive_4.eq
    rwa [Fin.sum_univ_four] at this
  exact main_inequality_under_one_condition u hsum sub_equiv_inductive_4.ne (C.S y) d L Θ hL hΘ h_int_part_zero h2 h1

theorem grade_zero_of_lex_element (c : Multiplicative (ℝ ×ₗ ℤ)) :
    valuation_int_part (c : Γ) = -(ofLex (Multiplicative.toAdd c)).2 := by
  unfold valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem grade_zero_mul {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (x * y) = 0 := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]; exact hx0 ▸ hx
  by_cases hy0 : y = 0
  · rw [hy0, mul_zero]; exact hy0 ▸ hy
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy0
  rw [← WithZero.coe_mul, grade_zero_of_lex_element]
  rw [grade_zero_of_lex_element] at hx hy
  rw [toAdd_mul, ofLex_add, Prod.snd_add]
  omega

theorem grade_zero_pow {x : Γ} (hx : valuation_int_part x = 0) (n : ℕ) : valuation_int_part (x ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, ← WithZero.coe_one, grade_zero_of_lex_element]; simp
  | succ n ih => rw [pow_succ]; exact grade_zero_mul ih hx

theorem valuation_zero_of_max {x y : Γ} (hx : valuation_int_part x = 0) (hy : valuation_int_part y = 0) : valuation_int_part (max x y) = 0 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem sth_weight_of_two_lt_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) : S.base_valuation 2 < 1 := by
  have := S.small
  simpa using this

theorem sth_weight_le_of_dir_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : valuation_int_part M = 0)
    (h : S.w d g ≤ M) : S.base_valuation g ≤ M := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]; exact zero_le
  have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have omega1_relation : M ≠ 0 := fun h0 => hgd (le_antisymm (h0 ▸ h) zero_le)
  apply valuation_map_injective_on_kernel ((Valuation.ne_zero_iff _).2 hg) omega1_relation (S.valuation_int_zero g) hM
  rw [← S.size d g]
  exact valuation_map_monotone_valuation_map_and_derivation_transfer hgd h

theorem sth_weight_ge_of_dir_ge {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : valuation_int_part M = 0)
    (h : M ≤ S.w d g) : M ≤ S.base_valuation g := by
  by_cases omega1_relation : M = 0
  · rw [omega1_relation]; exact zero_le
  have hg : g ≠ 0 := fun hg =>
    omega1_relation (le_antisymm (by rw [hg, Valuation.map_zero] at h; exact h) zero_le)
  apply valuation_map_injective_on_kernel omega1_relation ((Valuation.ne_zero_iff _).2 hg) hM (S.valuation_int_zero g)
  rw [← S.size d g]
  exact valuation_map_monotone_valuation_map_and_derivation_transfer omega1_relation h

theorem sth_weight_eq_of_dir_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g : F} {M : Γ} (hM : valuation_int_part M = 0)
    (h : S.w d g = M) : S.base_valuation g = M :=
  le_antisymm (sth_weight_le_of_dir_le S d hM h.le) (sth_weight_ge_of_dir_ge S d hM h.ge)

theorem sth_weight_two_eq_dir_weight_two {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 = S.base_valuation 2 := by
  have h := S.const d 2
  rw [map_ofNat] at h
  exact (sth_weight_eq_of_dir_eq S d h rfl).symm

theorem valuation_max_of_four_explicit {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    norm_sup w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  simp [norm_sup, Fin.univ_succ, Finset.sup_insert, max_assoc]

theorem pairwise_min_sort_explicit {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sorted_index_map w u 0 = (if w (u 1) < w (u 0) then u 1 else u 0) ∧
    sorted_index_map w u 1 = (if w (u 1) < w (u 0) then u 0 else u 1) ∧
    sorted_index_map w u 2 = (if w (u 3) < w (u 2) then u 3 else u 2) ∧
    sorted_index_map w u 3 = (if w (u 3) < w (u 2) then u 2 else u 3) := by
  unfold sorted_index_map
  split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem swap_halves_explicit {F : Type} (a : Fin 4 → F) :
    swap_last_two a 0 = a 2 ∧ swap_last_two a 1 = a 3 ∧ swap_last_two a 2 = a 0 ∧ swap_last_two a 3 = a 1 := by
  simp [swap_last_two]

theorem valuation_of_min_pair_01 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (sorted_index_map w u 1) = max (w (u 0)) (w (u 1)) := by
  rw [(pairwise_min_sort_explicit w u).2.1]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

theorem valuation_of_min_pair_23 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (sorted_index_map w u 3) = max (w (u 2)) (w (u 3)) := by
  rw [(pairwise_min_sort_explicit w u).2.2.2]
  split_ifs with h
  · exact (max_eq_left h.le).symm
  · exact (max_eq_right (not_lt.1 h)).symm

theorem sorted_pair_01_le {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (sorted_index_map w u 0) ≤ w (sorted_index_map w u 1) := by
  obtain ⟨e0, e1, -, -⟩ := pairwise_min_sort_explicit w u
  rw [e0, e1]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h

theorem sorted_pair_23_le {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w (sorted_index_map w u 2) ≤ w (sorted_index_map w u 3) := by
  obtain ⟨-, -, e2, ratio_bilinear_derivation_difference⟩ := pairwise_min_sort_explicit w u
  rw [e2, ratio_bilinear_derivation_difference]
  split_ifs with h
  · exact h.le
  · exact not_lt.1 h

theorem pairwise_min_preserves_sum {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sorted_index_map w u 0 + sorted_index_map w u 1 = u 0 + u 1 ∧ sorted_index_map w u 2 + sorted_index_map w u 3 = u 2 + u 3 := by
  obtain ⟨e0, e1, e2, ratio_bilinear_derivation_difference⟩ := pairwise_min_sort_explicit w u
  rw [e0, e1, e2, ratio_bilinear_derivation_difference]
  constructor <;> split_ifs <;> ring

theorem pairwise_min_nonzero {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (i : Fin 4) : sorted_index_map w u i ≠ 0 := by
  simp only [sorted_index_map, Function.comp]
  exact kernel_nonzero_3 _

theorem max_valuation_of_sorted_pairs {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    norm_sup w (sorted_index_map w u) = max (w (sorted_index_map w u 1)) (w (sorted_index_map w u 3)) ∧
    norm_sup w (swap_last_two (sorted_index_map w u)) = max (w (sorted_index_map w u 3)) (w (sorted_index_map w u 1)) := by
  obtain ⟨a0, a1, a2, a3⟩ := swap_halves_explicit (sorted_index_map w u)
  rw [valuation_max_of_four_explicit, valuation_max_of_four_explicit, a0, a1, a2, a3,
    max_eq_right (sorted_pair_01_le w u), max_eq_right (sorted_pair_23_le w u)]
  exact ⟨rfl, rfl⟩

theorem max_val_of_pairwise_max {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (u : Fin 4 → F) :
    S.base_valuation (sorted_index_map (S.w d) u 1) = max (S.base_valuation (u 0)) (S.base_valuation (u 1)) ∧
    S.base_valuation (sorted_index_map (S.w d) u 3) = max (S.base_valuation (u 2)) (S.base_valuation (u 3)) := by
  obtain ⟨-, e1, -, ratio_bilinear_derivation_difference⟩ := pairwise_min_sort_explicit (S.w d) u
  rw [e1, ratio_bilinear_derivation_difference]
  constructor
  · split_ifs with h
    · exact (max_eq_left (derivation_weight_monotone_valuation_map_and_derivation_transfer S d h.le)).symm
    · exact (max_eq_right (derivation_weight_monotone_valuation_map_and_derivation_transfer S d (not_lt.1 h))).symm
  · split_ifs with h
    · exact (max_eq_left (derivation_weight_monotone_valuation_map_and_derivation_transfer S d h.le)).symm
    · exact (max_eq_right (derivation_weight_monotone_valuation_map_and_derivation_transfer S d (not_lt.1 h))).symm

theorem val_div_eq_sub {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g / h) = derivative_ratio_valuation_dichotomy_main D g - derivative_ratio_valuation_dichotomy_main D h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem val_ratio_lt_L {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (a : Fin 4 → F) (L Θ : Γ)
    (kernel_nonzero_3 : ∀ i, a i ≠ 0) (hL : L ≠ 0) (h_covering_condition : valuation_int_part L = 0) (h2 : Θ ≤ S.base_valuation 2)
    (h23 : S.w d (a 2) ≤ S.w d (a 3)) (hs : S.w d (a 0 + a 1) < norm_sup (S.w d) a)
    (hH : single_map_equivalence_data D (S.w d) (S.δ d) a Θ) (is_homogeneous : S.w d (lam D a) = L)
    (hdist : S.w d (a 0) ≠ S.w d (a 1)) (h_hecke_relation_exists : S.base_valuation (a 0) = S.base_valuation (a 1)) :
    S.base_valuation (derivative_ratio_valuation_dichotomy_main D (a 0 / a 1)) < L := by
  have hsum : S.w d (a 0 + a 1) = max (S.w d (a 0)) (S.w d (a 1)) :=
    Valuation.map_add_of_distinct_val _ hdist
  have term_kkkmqk : S.w d (a 3) = norm_sup (S.w d) a := by
    rw [valuation_max_of_four_explicit] at hs ⊢
    rw [hsum, max_eq_right h23] at hs
    rw [max_eq_right h23]
    rcases lt_max_iff.1 hs with h | h
    · exact absurd h (lt_irrefl _)
    · exact (max_eq_right h.le).symm
  obtain ⟨c1, -, matrix_divisibility_implies_subspace_preservation, -⟩ := hH term_kkkmqk
  have aeval_homogeneous_scaling_span_integrality_transcendence := sth_weight_of_two_lt_one S
  have h_defect_lower_bound : Θ ≤ 1 := h2.trans aeval_homogeneous_scaling_span_integrality_transcendence.le
  have hs0 : S.w d (a 1 / a 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3))
  have hb : S.w d (a 0 / a 1 * ratio_over_lam D a ^ 7) ≤ S.w d (2 ^ 7) := by
    refine matrix_divisibility_implies_subspace_preservation.trans (max_le ?_ ?_)
    · rw [map_pow, mul_div_assoc]
      refine (mul_le_mul_right ?_ _).trans (mul_one _).le
      rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hs0)), one_mul]
      calc Θ ^ 4 = Θ ^ 3 * Θ := pow_succ _ _
        _ ≤ Θ ^ 3 * 1 := mul_le_mul_right h_defect_lower_bound _
        _ = Θ ^ 3 := mul_one _
        _ ≤ _ := pow_le_pow_left' c1 3
    · rw [map_pow, sth_weight_two_eq_dir_weight_two]
      exact pow_le_pow_left' h2 7
  have h0 := derivation_weight_monotone_valuation_map_and_derivation_transfer S d hb
  have h_lam_nonneg : S.base_valuation (lam D a) = L := sth_weight_eq_of_dir_eq S d h_covering_condition is_homogeneous
  have hq : S.base_valuation (a 0 / a 1) = 1 := by
    rw [map_div₀, h_hecke_relation_exists, div_self ((Valuation.ne_zero_iff _).2 (kernel_nonzero_3 1))]
  rw [map_mul, hq, one_mul, map_pow, map_pow, ratio_over_lam, map_div₀, h_lam_nonneg] at h0
  have h7 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h0
  by_contra hc
  have h1 : 1 ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (a 0 / a 1)) / L := by
    rw [le_div_iff₀ (zero_lt_iff.2 hL), one_mul]
    exact not_lt.1 hc
  exact absurd (h1.trans h7) (not_le.2 aeval_homogeneous_scaling_span_integrality_transcendence)

theorem val_div_antisym {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g / h) = -derivative_ratio_valuation_dichotomy_main D (h / g) := by
  rw [val_div_eq_sub hg hh, val_div_eq_sub hh hg]
  ring

theorem val_ratios_lt_L {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hL : L ≠ 0) (h_covering_condition : valuation_int_part L = 0)
    (h2 : Θ ≤ S.base_valuation 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.base_valuation (derivative_ratio_valuation_dichotomy_main D (sorted_index_map S.base_valuation u 1 / sorted_index_map (S.w d) u 1)) < L ∧
      S.base_valuation (derivative_ratio_valuation_dichotomy_main D (sorted_index_map S.base_valuation u 3 / sorted_index_map (S.w d) u 3)) < L := by
  obtain ⟨hl, hs, h_second_component_9, h_analytic_on_nhd⟩ := h1
  have b_ne_zero_x := pairwise_min_nonzero (S.w d) u kernel_nonzero_3
  obtain ⟨hb01, diff_lt_norm_pow⟩ := pairwise_min_preserves_sum (S.w d) u
  obtain ⟨hnb, hna⟩ := max_valuation_of_sorted_pairs (S.w d) u
  have norm_sq_eq_x : norm_sup (S.w d) u = max (S.w d (sorted_index_map (S.w d) u 1)) (S.w d (sorted_index_map (S.w d) u 3)) := by
    rw [valuation_max_of_four_explicit, valuation_of_min_pair_01, valuation_of_min_pair_23]
  obtain ⟨c0, c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := pairwise_min_sort_explicit S.base_valuation u
  obtain ⟨e0, e1, e2, ratio_bilinear_derivation_difference⟩ := pairwise_min_sort_explicit (S.w d) u
  obtain ⟨a0, a1, a2, a3⟩ := swap_halves_explicit (sorted_index_map (S.w d) u)
  have hom1 : derivative_ratio_valuation_dichotomy_main D (1 : F) = 0 := by simp [derivative_ratio_valuation_dichotomy_main]
  have hpos : (0 : Γ) < L := zero_lt_iff.2 hL
  constructor
  · rw [c1, e1]
    by_cases h0 : S.base_valuation (u 1) < S.base_valuation (u 0) <;> by_cases hd : S.w d (u 1) < S.w d (u 0)
    · rw [if_pos h0, if_pos hd, div_self (kernel_nonzero_3 0), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (derivation_weight_monotone_valuation_map_and_derivation_transfer S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have ht := val_ratio_lt_L S d (sorted_index_map (S.w d) u) L Θ b_ne_zero_x hL h_covering_condition h2
        (sorted_pair_23_le (S.w d) u) (by rw [hb01, hnb, ← norm_sq_eq_x]; exact hs) h_second_component_9 hl
        (by rw [e0, e1, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [e0, e1, if_pos hd, if_pos hd]
            exact le_antisymm (derivation_weight_monotone_valuation_map_and_derivation_transfer S d hd.le) (not_lt.1 h0))
      rwa [e0, e1, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (kernel_nonzero_3 1), hom1, Valuation.map_zero]; exact hpos
  · rw [matrix_divisibility_implies_subspace_preservation, ratio_bilinear_derivation_difference]
    by_cases h0 : S.base_valuation (u 3) < S.base_valuation (u 2) <;> by_cases hd : S.w d (u 3) < S.w d (u 2)
    · rw [if_pos h0, if_pos hd, div_self (kernel_nonzero_3 2), hom1, Valuation.map_zero]; exact hpos
    · exact absurd (derivation_weight_monotone_valuation_map_and_derivation_transfer S d (not_lt.1 hd)) (not_le.2 h0)
    · rw [if_neg h0, if_pos hd]
      have hane : ∀ i, swap_last_two (sorted_index_map (S.w d) u) i ≠ 0 := by
        intro i
        fin_cases i
        · exact a0 ▸ b_ne_zero_x 2
        · exact a1 ▸ b_ne_zero_x 3
        · exact a2 ▸ b_ne_zero_x 0
        · exact a3 ▸ b_ne_zero_x 1
      have is_homogeneous : S.w d (lam D (swap_last_two (sorted_index_map (S.w d) u))) = L := by
        rw [← hl]
        simp only [lam]
        rw [a1, a3, val_div_antisym (b_ne_zero_x 3) (b_ne_zero_x 1), Valuation.map_neg]
      have ht := val_ratio_lt_L S d (swap_last_two (sorted_index_map (S.w d) u)) L Θ hane hL h_covering_condition h2
        (by rw [a2, a3]; exact sorted_pair_01_le (S.w d) u)
        (by rw [a0, a1, diff_lt_norm_pow, hsum, Valuation.map_neg, hna, max_comm, ← norm_sq_eq_x]; exact hs) h_analytic_on_nhd is_homogeneous
        (by rw [a0, a1, e2, ratio_bilinear_derivation_difference, if_pos hd, if_pos hd]; exact hd.ne)
        (by rw [a0, a1, e2, ratio_bilinear_derivation_difference, if_pos hd, if_pos hd]
            exact le_antisymm (derivation_weight_monotone_valuation_map_and_derivation_transfer S d hd.le) (not_lt.1 h0))
      rwa [a0, a1, e2, ratio_bilinear_derivation_difference, if_pos hd, if_pos hd] at ht
    · rw [if_neg h0, if_neg hd, div_self (kernel_nonzero_3 3), hom1, Valuation.map_zero]; exact hpos

theorem lam_of_max_eq_L {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (hL : L ≠ 0) (h_covering_condition : valuation_int_part L = 0)
    (h2 : Θ ≤ S.base_valuation 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    S.base_valuation (lam D (sorted_index_map S.base_valuation u)) = L := by
  obtain ⟨hx, hy⟩ := val_ratios_lt_L S d u L Θ kernel_nonzero_3 hsum hL h_covering_condition h2 h1
  have hlb : S.base_valuation (lam D (sorted_index_map (S.w d) u)) = L := sth_weight_eq_of_dir_eq S d h_covering_condition h1.1
  have b_ne_zero_x := pairwise_min_nonzero (S.w d) u kernel_nonzero_3
  have h_tensor_nonzero := pairwise_min_nonzero S.base_valuation u kernel_nonzero_3
  have key : lam D (sorted_index_map S.base_valuation u) = lam D (sorted_index_map (S.w d) u) +
      (derivative_ratio_valuation_dichotomy_main D (sorted_index_map S.base_valuation u 1 / sorted_index_map (S.w d) u 1) - derivative_ratio_valuation_dichotomy_main D (sorted_index_map S.base_valuation u 3 / sorted_index_map (S.w d) u 3)) := by
    simp only [lam]
    rw [val_div_eq_sub (h_tensor_nonzero 1) (h_tensor_nonzero 3), val_div_eq_sub (b_ne_zero_x 1) (b_ne_zero_x 3),
      val_div_eq_sub (h_tensor_nonzero 1) (b_ne_zero_x 1), val_div_eq_sub (h_tensor_nonzero 3) (b_ne_zero_x 3)]
    ring
  rw [key, Valuation.map_add_eq_of_lt_left _ ?_, hlb]
  rw [hlb]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx hy)

theorem val_quotient_lower_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (x1 n0_cubed_le_n parameter_y_at_least_one h_zero_set_cover : F) (Θ : Γ)
    (h_int_part_zero : valuation_int_part Θ = 0) (h2 : Θ ≤ S.base_valuation 2) (hx3 : n0_cubed_le_n ≠ 0) (e1 : S.base_valuation x1 = S.base_valuation parameter_y_at_least_one)
    (ratio_bilinear_derivation_difference : S.base_valuation n0_cubed_le_n = S.base_valuation h_zero_set_cover) (hd : S.w d h_zero_set_cover = max (S.w d parameter_y_at_least_one) (S.w d h_zero_set_cover) → Θ ≤ S.w d (parameter_y_at_least_one / h_zero_set_cover))
    (hc : S.base_valuation n0_cubed_le_n = max (S.base_valuation x1) (S.base_valuation n0_cubed_le_n)) : Θ ≤ S.base_valuation (x1 / n0_cubed_le_n) := by
  rcases lt_or_ge (S.w d h_zero_set_cover) (S.w d parameter_y_at_least_one) with h | h
  · have h' := derivation_weight_monotone_valuation_map_and_derivation_transfer S d h.le
    have heq : S.base_valuation x1 = S.base_valuation n0_cubed_le_n :=
      le_antisymm ((le_max_left _ _).trans hc.ge) (by rw [e1, ratio_bilinear_derivation_difference]; exact h')
    rw [map_div₀, heq, div_self ((Valuation.ne_zero_iff _).2 hx3)]
    exact h2.trans (sth_weight_of_two_lt_one S).le
  · have := sth_weight_ge_of_dir_ge S d h_int_part_zero (hd (max_eq_right h).symm)
    rw [map_div₀, e1, ratio_bilinear_derivation_difference, ← map_div₀]
    exact this

theorem val_quotient_pow7_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (s r t x : F) (M : Γ)
    (hM : valuation_int_part M = 0) (hd : S.w d (s / r) ^ 7 ≤ M) (hs : S.base_valuation t = S.base_valuation s) (hr : S.base_valuation x = S.base_valuation r) :
    S.base_valuation (t / x) ^ 7 ≤ M := by
  rw [map_div₀, hs, hr, ← map_div₀, ← map_pow]
  exact sth_weight_le_of_dir_le S d hM (by rw [map_pow]; exact hd)

theorem val_ratio_and_pow7_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (u : Fin 4 → F) (L Θ : Γ)
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (hsum : u 2 + u 3 = -(u 0 + u 1)) (h_int_part_zero : valuation_int_part Θ = 0)
    (h2 : Θ ≤ S.base_valuation 2) (h1 : One D (S.w d) (S.δ d) u L Θ) :
    ∀ b ∈ [sorted_index_map S.base_valuation u, swap_last_two (sorted_index_map S.base_valuation u)], S.base_valuation (b 3) = norm_sup S.base_valuation b →
      Θ ≤ S.base_valuation (b 1 / b 3) ∧ S.base_valuation ((b 0 + b 1) / b 3) ^ 7 ≤ max (S.base_valuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  obtain ⟨-, -, h_second_component_9, h_analytic_on_nhd⟩ := h1
  have h_tensor_nonzero := pairwise_min_nonzero S.base_valuation u kernel_nonzero_3
  obtain ⟨h_witness_19, h_binom_double_le_2⟩ := pairwise_min_preserves_sum S.base_valuation u
  obtain ⟨hb01, diff_lt_norm_pow⟩ := pairwise_min_preserves_sum (S.w d) u
  obtain ⟨hnb, hna⟩ := max_valuation_of_sorted_pairs (S.w d) u
  obtain ⟨hnc, hnca⟩ := max_valuation_of_sorted_pairs S.base_valuation u
  obtain ⟨a0, a1, a2, a3⟩ := swap_halves_explicit (sorted_index_map (S.w d) u)
  obtain ⟨pair_zero_eq_encode_decode_state, f1, f2, parametric_hypotheses_imply_cardinality_bound⟩ := swap_halves_explicit (sorted_index_map S.base_valuation u)
  obtain ⟨g1, unit_valuation_of_u3⟩ := max_val_of_pairwise_max S d u
  have product_le_c_m_sq_both_le_m := valuation_of_min_pair_01 S.base_valuation u
  have product_le_c_m_sq_one_le_cm_sym := valuation_of_min_pair_23 S.base_valuation u
  have hM : valuation_int_part (max (S.base_valuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7)) = 0 :=
    valuation_zero_of_max (grade_zero_mul (grade_zero_pow (S.valuation_int_zero 2) 7)
      (grade_zero_pow h_int_part_zero 4)) (grade_zero_pow h_int_part_zero 7)
  have h23 : S.base_valuation (u 2 + u 3) = S.base_valuation (u 0 + u 1) := by rw [hsum, Valuation.map_neg]
  have norm_sq_eq_x : norm_sup S.base_valuation u = max (S.base_valuation (sorted_index_map S.base_valuation u 1)) (S.base_valuation (sorted_index_map S.base_valuation u 3)) := by
    rw [valuation_max_of_four_explicit, product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm_sym]
  have hD : ∃ s r : F, S.base_valuation s = S.base_valuation (u 0 + u 1) ∧ S.base_valuation r = norm_sup S.base_valuation u ∧
      S.w d (s / r) ^ 7 ≤ max (S.base_valuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
    rw [← sth_weight_two_eq_dir_weight_two S d]
    rcases le_total (S.w d (sorted_index_map (S.w d) u 1)) (S.w d (sorted_index_map (S.w d) u 3)) with h | h
    · refine ⟨_, _, by rw [hb01], ?_, (h_second_component_9 (by rw [hnb, max_eq_right h])).2.1⟩
      have h' := derivation_weight_monotone_valuation_map_and_derivation_transfer S d h
      rw [norm_sq_eq_x, product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm_sym, ← g1, ← unit_valuation_of_u3, max_eq_right h']
    · refine ⟨_, _, by rw [a0, a1, diff_lt_norm_pow, h23], ?_, (h_analytic_on_nhd (by rw [a3, hna, max_eq_right h])).2.1⟩
      have h' := derivation_weight_monotone_valuation_map_and_derivation_transfer S d h
      rw [a3, norm_sq_eq_x, product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm_sym, ← g1, ← unit_valuation_of_u3, max_eq_left h']
  obtain ⟨s, r, hs, hr, hsr⟩ := hD
  intro b hb h_growth_bound_5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨?_, val_quotient_pow7_bound S d s r _ _ _ hM hsr (by rw [h_witness_19, hs])
      (by rw [h_growth_bound_5, hr, hnc, norm_sq_eq_x])⟩
    refine val_quotient_lower_bound S d _ _ (sorted_index_map (S.w d) u 1) (sorted_index_map (S.w d) u 3) Θ h_int_part_zero h2 (h_tensor_nonzero 3)
      (by rw [product_le_c_m_sq_both_le_m, g1]) (by rw [product_le_c_m_sq_one_le_cm_sym, unit_valuation_of_u3]) (fun h => (h_second_component_9 (by rw [hnb]; exact h)).1) (h_growth_bound_5.trans hnc)
  · refine ⟨?_, val_quotient_pow7_bound S d s r _ _ _ hM hsr (by rw [pair_zero_eq_encode_decode_state, f1, h_binom_double_le_2, h23, hs])
      (by rw [h_growth_bound_5, hr, hnca, norm_sq_eq_x]; exact max_comm _ _)⟩
    rw [f1, parametric_hypotheses_imply_cardinality_bound]
    refine val_quotient_lower_bound S d _ _ (sorted_index_map (S.w d) u 3) (sorted_index_map (S.w d) u 1) Θ h_int_part_zero h2 (h_tensor_nonzero 1)
      (by rw [product_le_c_m_sq_one_le_cm_sym, unit_valuation_of_u3]) (by rw [product_le_c_m_sq_both_le_m, g1])
      (fun h => by have := (h_analytic_on_nhd (by rw [a3, hna]; exact h)).1; rwa [a1, a3] at this)
      (by have h := h_growth_bound_5.trans hnca; rwa [parametric_hypotheses_imply_cardinality_bound] at h)

theorem unified_valuation_bounds : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, min_pair_ratio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → valuation_int_part L = 0 → Θ ≠ 0 → valuation_int_part Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).base_valuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      (C.S y).base_valuation (lam D (sorted_index_map (C.S y).base_valuation u)) = L ∧
      ∀ b ∈ [sorted_index_map (C.S y).base_valuation u, swap_last_two (sorted_index_map (C.S y).base_valuation u)], (C.S y).base_valuation (b 3) = norm_sup (C.S y).base_valuation b →
        Θ ≤ (C.S y).base_valuation (b 1 / b 3) ∧ (C.S y).base_valuation ((b 0 + b 1) / b 3) ^ 7 ≤ max ((C.S y).base_valuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := sub_equiv_inductive_4.eq
    rw [Fin.sum_univ_four] at h
    linear_combination h
  exact ⟨lam_of_max_eq_L (C.S y) d u L Θ sub_equiv_inductive_4.ne hsum hL h_covering_condition h2 h1,
    val_ratio_and_pow7_bound (C.S y) d u L Θ sub_equiv_inductive_4.ne hsum h_int_part_zero h2 h1⟩

def gamma_to_real_valuation : Γ →*₀ Γ :=
  WithZero.map'
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        apply Multiplicative.toAdd.injective
        apply ofLex.injective
        ext
        · rfl
        · simp }

theorem gamma_to_real_valuation_formula {γ : Γ} (h : γ ≠ 0) :
    gamma_to_real_valuation γ =
      ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [← WithZero.coe_unzero h]
  unfold gamma_to_real_valuation log_cubed_bound
  rw [WithZero.map'_coe, dif_neg h]
  rfl

theorem gamma_to_real_valuation_monotone : Monotone gamma_to_real_valuation := by
  intro a b hab
  by_cases ha : a = 0
  · rw [ha, map_zero]; exact zero_le'
  have hb : b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ hab) zero_le')
  have hl := valuation_map_monotone_valuation_map_and_derivation_transfer ha hab
  rw [gamma_to_real_valuation_formula ha, gamma_to_real_valuation_formula hb, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  rcases hl.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem gamma_to_real_valuation_fix {γ : Γ} (h : valuation_int_part γ = 0) : gamma_to_real_valuation γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [gamma_to_real_valuation_formula h0]
  unfold log_cubed_bound
  unfold valuation_int_part at h
  rw [dif_neg h0, neg_eq_zero] at h
  rw [dif_neg h0]
  conv_rhs => rw [← WithZero.coe_unzero h0]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · rfl
  · exact h.symm

theorem gamma_to_real_valuation_max (a b : Γ) :
    gamma_to_real_valuation (max a b) = max (gamma_to_real_valuation a) (gamma_to_real_valuation b) :=
  gamma_to_real_valuation_monotone.map_max

theorem val_eq_gamma_to_real {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) :
    gamma_to_real_valuation (S.w d g) = S.base_valuation g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have h2 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  rw [← gamma_to_real_valuation_fix (S.valuation_int_zero g), gamma_to_real_valuation_formula h1,
    gamma_to_real_valuation_formula h2, S.size]

theorem derivation_quotient_rule_valuation_injectivity_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (a / b) = (D a * b - a * D b) / (a * b) := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem derivation_quotient_antisymmetry_valuation_injectivity_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : derivative_ratio_valuation_dichotomy_main D (b / a) = -derivative_ratio_valuation_dichotomy_main D (a / b) := by
  rw [derivation_quotient_rule_valuation_injectivity_and_permutation_symmetry D hb ha, derivation_quotient_rule_valuation_injectivity_and_permutation_symmetry D ha hb]
  field_simp
  ring

theorem lam_swap_antisymmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : Fin 4 → F) (h1 : x 1 ≠ 0) (h3 : x 3 ≠ 0) :
    lam D (swap_last_two x) = -lam D x := by
  unfold lam
  exact derivation_quotient_antisymmetry_valuation_injectivity_and_permutation_symmetry D h1 h3

theorem swap_involution_valuation_injectivity_and_permutation_symmetry {F : Type} (x : Fin 4 → F) : swap_last_two (swap_last_two x) = x := by
  funext i
  fin_cases i <;> rfl

theorem valuation_swap_commutes {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sorted_index_map w (swap_last_two u) = swap_last_two (sorted_index_map w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h2 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [sorted_index_map, swap_last_two, h1, h2, swap_apply_def]

theorem max_valuation_of_four {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    norm_sup w v = max (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · have h : ∀ i, w (v i) ≤ norm_sup w v := fun i =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem max_valuation_perm_invariant_valuation_injectivity_and_permutation_symmetry {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_sup w (v ∘ σ) = norm_sup w v := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem max_valuation_invariant {F : Type} [Field F] (w w' : Valuation F Γ) (v : Fin 4 → F) :
    norm_sup w (sorted_index_map w' v) = norm_sup w v := by
  unfold sorted_index_map
  rw [← Equiv.Perm.coe_mul]
  exact max_valuation_perm_invariant_valuation_injectivity_and_permutation_symmetry w v _

theorem max_valuation_swap_invariant {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    norm_sup w (swap_last_two v) = norm_sup w v := by
  rw [max_valuation_of_four, max_valuation_of_four]
  exact max_comm _ _

theorem preserves_nonzero_valuation_injectivity_and_permutation_symmetry {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (h : ∀ i, v i ≠ 0) (i : Fin 4) : sorted_index_map w v i ≠ 0 := by
  unfold sorted_index_map
  exact h _

theorem valuation_strict_triangle_equality {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w b = w a := by
  have e : b = (a + b) + -a := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (by rwa [Valuation.map_neg]), Valuation.map_neg]

theorem dir_weight_strict_monotone {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.base_valuation g < S.base_valuation h) : S.w d g < S.w d h := by
  by_contra hc
  exact absurd (derivation_weight_monotone_valuation_map_and_derivation_transfer S d (not_lt.1 hc)) (not_le.2 hgh)

theorem max_valuation_transfer_valuation_injectivity_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (v : Fin 4 → F) (i : Fin 4)
    (h : S.w d (v i) = norm_sup (S.w d) v) : S.base_valuation (v i) = norm_sup S.base_valuation v := by
  apply le_antisymm (Finset.le_sup (f := fun i => S.base_valuation (v i)) (Finset.mem_univ i))
  refine Finset.sup_le fun j _ => derivation_weight_monotone_valuation_map_and_derivation_transfer S d ?_
  rw [h]
  exact Finset.le_sup (f := fun i => S.w d (v i)) (Finset.mem_univ j)

theorem max_power_bound_lt_one {A2 Θ X : Γ} (hΘ : Θ ≠ 0) (mf_height_exponent_bound : Θ ≤ A2) (h2 : A2 < 1)
    (hX : Θ ≤ X) : max (A2 ^ 7 * Θ ^ 4 / X ^ 3) (Θ ^ 7) < 1 := by
  have theta_pos_x : 0 < Θ := zero_lt_iff.2 hΘ
  have h_defect_lower_bound : Θ < 1 := lt_of_le_of_lt mf_height_exponent_bound h2
  have h_pow_bound_7 : 0 < X ^ 3 := pow_pos (lt_of_lt_of_le theta_pos_x hX) 3
  apply max_lt
  · rw [div_lt_one₀ h_pow_bound_7]
    have h7 : A2 ^ 7 ≤ 1 := pow_le_one₀ zero_le h2.le
    calc A2 ^ 7 * Θ ^ 4 = (A2 ^ 7 * Θ) * Θ ^ 3 := by rw [mul_assoc, ← pow_succ']
      _ < Θ ^ 3 := mul_lt_of_lt_one_left (pow_pos theta_pos_x 3)
          (lt_of_le_of_lt (mul_le_of_le_one_left zero_le h7) h_defect_lower_bound)
      _ ≤ X ^ 3 := pow_le_pow_left₀ zero_le hX 3
  · exact pow_lt_one₀ zero_le h_defect_lower_bound (by norm_num)

theorem derivation_tuple_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (b : Fin 4 → F) (Θ : Γ)
    (h_int_part_zero : valuation_int_part Θ = 0) (hH : single_map_equivalence_data D (S.w d) (S.δ d) b Θ) (h_growth_bound_5 : S.w d (b 3) = norm_sup (S.w d) b) :
    Θ ≤ S.base_valuation (b 1 / b 3) ∧ S.base_valuation ((b 0 + b 1) / b 3) ^ 7 ≤ max (S.base_valuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
      S.base_valuation (b 0 / b 1 * ratio_over_lam D b ^ 7) ≤ max (S.base_valuation 2 ^ 7 * Θ ^ 4 / S.base_valuation (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  obtain ⟨h1, h2, h3, -⟩ := hH h_growth_bound_5
  have hw := val_eq_gamma_to_real S d
  have coeff_zero_eq_3 := gamma_to_real_valuation_fix h_int_part_zero
  refine ⟨?_, ?_, ?_⟩
  · have := gamma_to_real_valuation_monotone h1
    rwa [coeff_zero_eq_3, hw] at this
  · have := gamma_to_real_valuation_monotone h2
    simp only [gamma_to_real_valuation_max, map_div₀, map_mul, map_pow, hw, coeff_zero_eq_3] at this
    simpa only [map_mul, map_pow, map_div₀] using this
  · have := gamma_to_real_valuation_monotone h3
    simp only [gamma_to_real_valuation_max, map_div₀, map_mul, map_pow, hw, coeff_zero_eq_3] at this
    simpa only [map_mul, map_pow, map_div₀] using this

theorem swap_weight_bound_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b b' : Fin 4 → F) (h0 : b' 0 = b 1)
    (h1 : b' 1 = b 0) (h3 : b' 3 = b 3) (hb : ∀ i, b i ≠ 0) (h_hecke_relation_exists : w (b 0) = w (b 1))
    (is_homogeneous : lam D b' ≠ 0) {M : Γ} (hM : M < 1) (h : w (b' 0 / b' 1 * ratio_over_lam D b' ^ 7) ≤ M) :
    w (b 0 / b 1 * ratio_over_lam D b ^ 7) ≤ M := by
  unfold ratio_over_lam lam at *
  simp only [h0, h1, h3] at h is_homogeneous
  have hx : derivative_ratio_valuation_dichotomy_main D (b 1 / b 0) = -derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) := derivation_quotient_antisymmetry_valuation_injectivity_and_permutation_symmetry D (hb 0) (hb 1)
  have hxy : derivative_ratio_valuation_dichotomy_main D (b 0 / b 3) = derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) + derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) := by
    rw [derivation_quotient_rule_valuation_injectivity_and_permutation_symmetry D (hb 0) (hb 3), derivation_quotient_rule_valuation_injectivity_and_permutation_symmetry D (hb 0) (hb 1),
      derivation_quotient_rule_valuation_injectivity_and_permutation_symmetry D (hb 1) (hb 3)]
    have := hb 0
    have := hb 1
    have := hb 3
    field_simp
    ring
  rw [hx, hxy] at h
  rw [hxy] at is_homogeneous
  have hw01 : w (b 0 / b 1) = 1 := by
    rw [map_div₀, h_hecke_relation_exists, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  have h_bound_13 : w (b 1 / b 0) = 1 := by
    rw [map_div₀, h_hecke_relation_exists, div_self ((Valuation.ne_zero_iff _).2 (hb 1))]
  rw [map_mul, h_bound_13, one_mul, map_pow] at h
  rw [map_mul, hw01, one_mul, map_pow]
  generalize derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) = x at h is_homogeneous ⊢
  generalize derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) = y at h is_homogeneous ⊢
  have hlt : w (-x / (x + y)) < 1 := by
    by_contra hc
    exact absurd (lt_of_le_of_lt (le_trans (one_le_pow₀ (not_lt.1 hc)) h) hM) (lt_irrefl _)
  have hpos : 0 < w (x + y) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 is_homogeneous)
  rw [map_div₀, Valuation.map_neg, div_lt_one₀ hpos] at hlt
  have hy : w y = w (x + y) := by
    have e : y = (x + y) + -x := by ring
    rw [e, Valuation.map_add_eq_of_lt_left w (by rwa [Valuation.map_neg])]
    congr 1
    ring
  have heq : w (x / y) = w (-x / (x + y)) := by
    rw [map_div₀, map_div₀, Valuation.map_neg, hy]
  rw [heq]
  exact h

theorem derivation_log_ratio_identity_valuation_injectivity_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (p q : F) (hp : p ≠ 0) (hq : q ≠ 0) (hr : -1 - q * (1 + p) ≠ 0)
    (h_bound_20 : D q ≠ 0) :
    D (-1 - q * (1 + p)) / (-1 - q * (1 + p)) / -(D q / q) * (-1 - q * (1 + p)) =
      q * (1 + p) + q * p * (D p / p / (D q / q)) := by
  have hD : D (-1 - q * (1 + p)) = -(D q * (1 + p) + q * D p) := by
    simp only [map_sub, map_neg, Derivation.leibniz, Derivation.map_one_eq_zero, map_add,
      smul_eq_mul]
    ring
  rw [hD]
  generalize -1 - q * (1 + p) = r at hr ⊢
  field_simp

theorem valuation_bound_witt_vector {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (boolean_component_weight : ∀ i, v i ≠ 0) (h0 : w (v 0) = w (v 3))
    (h1 : w (v 1) = w (v 3)) (h2 : w (v 2) = w (v 3)) {M : Γ}
    (hA : w (v 0 / v 1 * ratio_over_lam D v ^ 7) ≤ M) (hE : w ((v 0 + v 1) / v 3) ^ 7 ≤ M) :
    w (swap_last_two v 0 / swap_last_two v 1 * ratio_over_lam D (swap_last_two v) ^ 7) ≤ M := by
  have e0 : swap_last_two v 0 = v 2 := rfl
  have e1 : swap_last_two v 1 = v 3 := rfl
  have ratio_bilinear_derivation_difference : swap_last_two v 3 = v 1 := rfl
  have h_decomp_5 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (boolean_component_weight 3)
  have hw01 : w (v 0 / v 1) = 1 := by rw [map_div₀, h0, h1, div_self h_decomp_5]
  have w_div_v_eq_one : w (v 0 / v 3) = 1 := by rw [map_div₀, h0, div_self h_decomp_5]
  have ratio_maps_to_one : w (v 2 / v 3) = 1 := by rw [map_div₀, h2, div_self h_decomp_5]
  unfold ratio_over_lam lam at hA ⊢
  rw [e0, e1, ratio_bilinear_derivation_difference]
  rw [map_mul, hw01, one_mul, map_pow] at hA
  rw [map_mul, ratio_maps_to_one, one_mul, map_pow]
  by_cases hl : derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) = 0
  · rw [derivation_quotient_antisymmetry_valuation_injectivity_and_permutation_symmetry D (boolean_component_weight 1) (boolean_component_weight 3), hl, neg_zero, div_zero, Valuation.map_zero,
      zero_pow (by norm_num)]
    exact zero_le
  have key : derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) / derivative_ratio_valuation_dichotomy_main D (v 3 / v 1) * (v 2 / v 3) =
      (v 0 + v 1) / v 3 + v 0 / v 3 * (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) / derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) := by
    have := boolean_component_weight 0
    have := boolean_component_weight 1
    have := boolean_component_weight 3
    have global_presentation_existence_conjecture_trivial : v 2 = -(v 0 + v 1 + v 3) := by linear_combination hsum
    have hr : v 2 / v 3 = -1 - v 1 / v 3 * (1 + v 0 / v 1) := by
      rw [global_presentation_existence_conjecture_trivial]
      field_simp
      ring
    have he : (v 0 + v 1) / v 3 = v 1 / v 3 * (1 + v 0 / v 1) := by
      field_simp
      ring
    have sum_ne_zero : v 0 / v 3 = v 1 / v 3 * (v 0 / v 1) := by
      field_simp
    have hr0 : -1 - v 1 / v 3 * (1 + v 0 / v 1) ≠ 0 := hr ▸ div_ne_zero (boolean_component_weight 2) (boolean_component_weight 3)
    have h_bound_20 : D (v 1 / v 3) ≠ 0 := fun h => hl (by unfold derivative_ratio_valuation_dichotomy_main; rw [h, zero_div])
    rw [derivation_quotient_antisymmetry_valuation_injectivity_and_permutation_symmetry D (boolean_component_weight 1) (boolean_component_weight 3), he, sum_ne_zero]
    unfold derivative_ratio_valuation_dichotomy_main
    rw [hr]
    exact derivation_log_ratio_identity_valuation_injectivity_and_permutation_symmetry D _ _ (div_ne_zero (boolean_component_weight 0) (boolean_component_weight 1)) (div_ne_zero (boolean_component_weight 1) (boolean_component_weight 3)) hr0 h_bound_20
  have hT : w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) / derivative_ratio_valuation_dichotomy_main D (v 3 / v 1)) ≤
      max (w ((v 0 + v 1) / v 3)) (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) / derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) := by
    have := congrArg w key
    rw [map_mul, ratio_maps_to_one, mul_one] at this
    rw [this]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
    rw [map_mul, w_div_v_eq_one, one_mul]
  refine le_trans (pow_le_pow_left₀ zero_le hT 7) ?_
  rcases le_total (w ((v 0 + v 1) / v 3)) (w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) / derivative_ratio_valuation_dichotomy_main D (v 1 / v 3))) with h | h
  · rw [max_eq_right h]; exact hA
  · rw [max_eq_left h]; exact hE

theorem valuation_bound_symmetric_function {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (u : Fin 4 → F) (Θ : Γ)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (kernel_nonzero_3 : ∀ i, u i ≠ 0) (hΘ : Θ ≠ 0) (h_int_part_zero : valuation_int_part Θ = 0)
    (mf_height_exponent_bound : Θ ≤ S.base_valuation 2) (hc : S.base_valuation (u 0 + u 1) < norm_sup S.base_valuation u)
    (hd : S.w d (u 0 + u 1) < norm_sup (S.w d) u) (is_homogeneous : lam D (sorted_index_map (S.w d) u) ≠ 0)
    (one_le_h : single_map_equivalence_data D (S.w d) (S.δ d) (sorted_index_map (S.w d) u) Θ)
    (h_coeff_vanishes_4 : single_map_equivalence_data D (S.w d) (S.δ d) (swap_last_two (sorted_index_map (S.w d) u)) Θ)
    (h3 : S.base_valuation (sorted_index_map S.base_valuation u 3) = norm_sup S.base_valuation (sorted_index_map S.base_valuation u)) :
    S.base_valuation (sorted_index_map S.base_valuation u 0 / sorted_index_map S.base_valuation u 1 * ratio_over_lam D (sorted_index_map S.base_valuation u) ^ 7) ≤
      max (S.base_valuation 2 ^ 7 * Θ ^ 4 / S.base_valuation (sorted_index_map S.base_valuation u 1 / sorted_index_map S.base_valuation u 3) ^ 3) (Θ ^ 7) := by
  have h2 : S.base_valuation 2 < 1 := S.small
  have theta_series_eq : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have sum_negation : S.base_valuation (u 2 + u 3) < norm_sup S.base_valuation u := by rw [theta_series_eq, Valuation.map_neg]; exact hc
  have h_w_sum_lt_norm : S.w d (u 2 + u 3) < norm_sup (S.w d) u := by rw [theta_series_eq, Valuation.map_neg]; exact hd
  rw [max_valuation_invariant] at h3
  have hn3 : ¬ S.base_valuation (u 3) < S.base_valuation (u 2) := by
    intro hlt
    have hs : sorted_index_map S.base_valuation u 3 = u 2 := by
      unfold sorted_index_map
      rw [if_pos hlt]
      split_ifs <;> simp [swap_apply_def]
    rw [hs] at h3
    have e : S.base_valuation (u 2 + u 3) = S.base_valuation (u 2) := Valuation.map_add_eq_of_lt_left _ hlt
    rw [e, h3] at sum_negation
    exact lt_irrefl _ sum_negation
  have sorted_index_map_eq : sorted_index_map S.base_valuation u 3 = u 3 := by
    unfold sorted_index_map
    rw [if_neg hn3]
    split_ifs <;> simp [swap_apply_def]
  rw [sorted_index_map_eq] at h3
  have pow_two_le_three : S.base_valuation (u 2) = S.base_valuation (u 3) :=
    valuation_strict_triangle_equality _ (by rw [add_comm, h3]; exact sum_negation)
  have hnz : ∀ (w : Valuation F Γ) i, w (u i) ≠ 0 := fun w i => (Valuation.ne_zero_iff _).2 (kernel_nonzero_3 i)
  by_cases h_poly_expr : S.w d (u 3) = norm_sup (S.w d) u
  · have h_val_bound_3 : S.w d (u 2) = S.w d (u 3) :=
      valuation_strict_triangle_equality _ (by rw [add_comm, h_poly_expr]; exact h_w_sum_lt_norm)
    have not_weight_lt : ¬ S.w d (u 3) < S.w d (u 2) := by rw [h_val_bound_3]; exact lt_irrefl _
    rcases lt_trichotomy (S.base_valuation (u 0)) (S.base_valuation (u 1)) with height_zero_one_bound | height_zero_one_bound | height_zero_one_bound
    · have hn : ¬ S.base_valuation (u 1) < S.base_valuation (u 0) := not_lt.2 height_zero_one_bound.le
      have hnd : ¬ S.w d (u 1) < S.w d (u 0) := not_lt.2 (dir_weight_strict_monotone S d height_zero_one_bound).le
      have hsA : sorted_index_map S.base_valuation u = u := by unfold sorted_index_map; rw [if_neg hn, if_neg hn3]; rfl
      have hsB : sorted_index_map (S.w d) u = u := by unfold sorted_index_map; rw [if_neg hnd, if_neg not_weight_lt]; rfl
      rw [hsB] at one_le_h
      rw [hsA]
      exact (derivation_tuple_bounds S d u Θ h_int_part_zero one_le_h h_poly_expr).2.2
    · have hn : ¬ S.base_valuation (u 1) < S.base_valuation (u 0) := by rw [height_zero_one_bound]; exact lt_irrefl _
      have hsA : sorted_index_map S.base_valuation u = u := by unfold sorted_index_map; rw [if_neg hn, if_neg hn3]; rfl
      rw [hsA]
      by_cases hb : S.w d (u 1) < S.w d (u 0)
      · have hsB : sorted_index_map (S.w d) u = u ∘ swap 0 1 :=     by unfold sorted_index_map; rw [if_pos hb, if_neg not_weight_lt]; rfl
        rw [hsB] at one_le_h is_homogeneous
        have h_growth_bound_5 : S.w d ((u ∘ swap 0 1) 3) = norm_sup  (S.w d) (u ∘ swap 0 1) := by
          rw [max_valuation_perm_invariant_valuation_injectivity_and_permutation_symmetry]
          simpa [swap_apply_def] using h_poly_expr
        obtain ⟨c1, -, matrix_divisibility_implies_subspace_preservation⟩ := derivation_tuple_bounds                 S d _ Θ h_int_part_zero one_le_h h_growth_bound_5
        have hX : S.base_valuation ((u ∘ swap 0 1) 1 / (u ∘ swap  0   1) 3) = S.base_valuation (u 1 / u 3) := by
          simp only [Function.comp_apply, swap_apply_right,    map_div₀, height_zero_one_bound]
          rw [show swap (0 : Fin 4) 1 3 = 3 by decide]
        rw [hX] at c1 matrix_divisibility_implies_subspace_preservation
        exact swap_weight_bound_transfer D S.base_valuation u (u ∘                   swap 0 1) (by simp) (by simp)
          (by simp [swap_apply_def]) kernel_nonzero_3 height_zero_one_bound is_homogeneous (max_power_bound_lt_one hΘ mf_height_exponent_bound h2 c1) matrix_divisibility_implies_subspace_preservation
      · have hsB : sorted_index_map (S.w d) u = u := by unfold      sorted_index_map; rw [if_neg hb, if_neg not_weight_lt]; rfl
        rw [hsB] at one_le_h
        exact (derivation_tuple_bounds S d u Θ h_int_part_zero          one_le_h             h_poly_expr).2.2
    · have pair_neq_f1 : S.w d (u 1) < S.w d (u 0) := dir_weight_strict_monotone S d height_zero_one_bound
      have hsA : sorted_index_map S.base_valuation u = u ∘ swap 0 1 := by unfold sorted_index_map; rw [if_pos height_zero_one_bound, if_neg hn3]; rfl
      have hsB : sorted_index_map (S.w d) u = u ∘ swap 0 1 := by unfold sorted_index_map; rw [if_pos pair_neq_f1, if_neg not_weight_lt]; rfl
      rw [hsB] at one_le_h
      rw [hsA]
      have h_growth_bound_5 : S.w d ((u ∘ swap 0 1) 3) = norm_sup (S.w d) (u ∘ swap 0 1) := by
        rw [max_valuation_perm_invariant_valuation_injectivity_and_permutation_symmetry]
        simpa [swap_apply_def] using h_poly_expr
      exact (derivation_tuple_bounds S d _ Θ h_int_part_zero one_le_h h_growth_bound_5).2.2
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (u i))
    have hi' : S.w d (u i) = norm_sup (S.w d) u := hi.symm
    have zero_one_in_off_diag : S.w d (u 0) = norm_sup (S.w d) u ∧ S.w d (u 1) = norm_sup (S.w d) u := by
      fin_cases i
      · have h1 := valuation_strict_triangle_equality (S.w d) (a := u 0) (b := u 1)
          (by simp only [Fin.zero_eta] at hi'; rw [hi']; exact hd)
        simp only [Fin.zero_eta] at hi'
        exact ⟨hi', h1.trans hi'⟩
      · have h1 := valuation_strict_triangle_equality (S.w d) (a := u 1) (b := u 0)
          (by simp only [Fin.mk_one] at hi'; rw [add_comm, hi']; exact hd)
        simp only [Fin.mk_one] at hi'
        exact ⟨h1.trans hi', hi'⟩
      · have h1 := valuation_strict_triangle_equality (S.w d) (a := u 2) (b := u 3)
          (by rw [show u 2 = u ⟨2, by norm_num⟩ from rfl, hi']; exact h_w_sum_lt_norm)
        exact absurd (h1.trans hi') h_poly_expr
      · exact absurd hi' h_poly_expr
    have h_poly_coeff_nonneg : S.base_valuation (u 0) = norm_sup S.base_valuation u := max_valuation_transfer_valuation_injectivity_and_permutation_symmetry S d u 0 zero_one_in_off_diag.1
    have hA1 : S.base_valuation (u 1) = norm_sup S.base_valuation u := max_valuation_transfer_valuation_injectivity_and_permutation_symmetry S d u 1 zero_one_in_off_diag.2
    have hn : ¬ S.base_valuation (u 1) < S.base_valuation (u 0) := by rw [h_poly_coeff_nonneg, hA1]; exact lt_irrefl _
    have hsA : sorted_index_map S.base_valuation u = u := by unfold sorted_index_map; rw [if_neg hn, if_neg hn3]; rfl
    rw [hsA]
    have hnA : norm_sup S.base_valuation u ≠ 0 := by rw [← h3]; exact hnz _ 3
    have kronecker_delta_eq_one_5 : S.base_valuation (u 3 / u 1) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have delta_index_eq_3 : S.base_valuation (u 1 / u 3) = 1 := by rw [map_div₀, h3, hA1, div_self hnA]
    have j_pow_eq_inv : S.base_valuation (u 2 / u 1) = 1 := by rw [map_div₀, pow_two_le_three, h3, hA1, div_self hnA]
    have hnd : ¬ S.w d (u 1) < S.w d (u 0) := by rw [zero_one_in_off_diag.1, zero_one_in_off_diag.2]; exact lt_irrefl _
    have key : S.base_valuation (swap_last_two u 0 / swap_last_two u 1 * ratio_over_lam D (swap_last_two u) ^ 7) ≤
        max (S.base_valuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
        S.base_valuation ((u 2 + u 3) / u 1) ^ 7 ≤ max (S.base_valuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
      by_cases hb : S.w d (u 3) < S.w d (u 2)
      · have hsB : sorted_index_map (S.w d) u = u ∘ swap 2 3 := by unfold sorted_index_map; rw [if_neg hnd, if_pos hb]; rfl
        rw [hsB] at h_coeff_vanishes_4 is_homogeneous
        have h_growth_bound_5 : S.w d (swap_last_two (u ∘ swap 2 3) 3) = norm_sup (S.w d) (swap_last_two (u ∘ swap 2 3)) := by
          rw [max_valuation_swap_invariant, max_valuation_perm_invariant_valuation_injectivity_and_permutation_symmetry]
          simpa [swap_last_two, swap_apply_def] using zero_one_in_off_diag.2
        obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := derivation_tuple_bounds S d            _ Θ h_int_part_zero h_coeff_vanishes_4 h_growth_bound_5
        have e0 : swap_last_two (u ∘ swap 2 3) 0 = u 3 := by simp [swap_last_two, swap_apply_def]
        have e1 : swap_last_two (u ∘ swap 2 3) 1 = u 2 := by simp [swap_last_two, swap_apply_def]
        have ratio_bilinear_derivation_difference : swap_last_two (u ∘ swap 2 3) 3 = u 1 := by simp [swap_last_two, swap_apply_def]
        rw [e0, e1, ratio_bilinear_derivation_difference, j_pow_eq_inv, one_pow, div_one] at matrix_divisibility_implies_subspace_preservation
        rw [e0, e1, ratio_bilinear_derivation_difference, add_comm] at c2
        refine ⟨?_, c2⟩
        have hl' : lam D (swap_last_two (u ∘ swap 2 3)) ≠ 0 :=   by
          rw [lam_swap_antisymmetry D _ (by simpa                        [swap_apply_def] using kernel_nonzero_3 1)
            (by simpa [swap_apply_def] using kernel_nonzero_3 2)]
          exact neg_ne_zero.2 is_homogeneous
        have hM : max (S.base_valuation 2 ^ 7 * Θ ^ 4) (Θ ^ 7) < 1 := by
          have := max_power_bound_lt_one (X := 1) hΘ mf_height_exponent_bound              h2 (le_trans mf_height_exponent_bound h2.le)
          rwa [one_pow, div_one] at this
        exact swap_weight_bound_transfer D S.base_valuation (swap_last_two u) (swap_last_two     (u ∘ swap 2 3))
          (by simp [swap_last_two, swap_apply_def]) (by simp [swap_last_two, swap_apply_def])
          (by simp [swap_last_two, swap_apply_def]) (fun j =>    by fin_cases j <;> exact kernel_nonzero_3 _)
          (by simpa [swap_last_two] using pow_two_le_three) hl' hM matrix_divisibility_implies_subspace_preservation
      · have hsB : sorted_index_map (S.w d) u = u := by unfold sorted_index_map; rw [if_neg hnd, if_neg hb]; rfl
        rw [hsB] at h_coeff_vanishes_4
        have h_growth_bound_5 : S.w d (swap_last_two u 3) = norm_sup (S.w d) (swap_last_two u) := by
          rw [max_valuation_swap_invariant]
          exact zero_one_in_off_diag.2
        obtain ⟨-, c2, matrix_divisibility_implies_subspace_preservation⟩ := derivation_tuple_bounds      S d _ Θ h_int_part_zero h_coeff_vanishes_4 h_growth_bound_5
        have e1 : swap_last_two u 1 = u 3 := rfl
        have ratio_bilinear_derivation_difference : swap_last_two u 3 = u 1 := rfl
        have e0 : swap_last_two u 0 = u 2 := rfl
        rw [e1, ratio_bilinear_derivation_difference, kronecker_delta_eq_one_5, one_pow, div_one] at matrix_divisibility_implies_subspace_preservation
        rw [e0, e1, ratio_bilinear_derivation_difference] at c2
        exact ⟨matrix_divisibility_implies_subspace_preservation, c2⟩
    have boolean_component_weight := valuation_bound_witt_vector D S.base_valuation (swap_last_two u)
      (by show u 2 + u 3 + u 0 + u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact kernel_nonzero_3 _)
      (show S.base_valuation (u 2) = S.base_valuation (u 1) by rw [pow_two_le_three, h3, hA1])
      (show S.base_valuation (u 3) = S.base_valuation (u 1) by rw [h3, hA1])
      (show S.base_valuation (u 0) = S.base_valuation (u 1) by rw [h_poly_coeff_nonneg, hA1]) key.1 key.2
    rw [swap_involution_valuation_injectivity_and_permutation_symmetry] at boolean_component_weight
    rw [delta_index_eq_3, one_pow, div_one]
    exact boolean_component_weight

theorem main_valuation_bound_unified : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, min_pair_ratio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → valuation_int_part L = 0 → Θ ≠ 0 → valuation_int_part Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).base_valuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [sorted_index_map (C.S y).base_valuation u, swap_last_two (sorted_index_map (C.S y).base_valuation u)], (C.S y).base_valuation (b 3) = norm_sup (C.S y).base_valuation b →
        (C.S y).base_valuation (b 0 / b 1 * ratio_over_lam D b ^ 7) ≤ max ((C.S y).base_valuation 2 ^ 7 * Θ ^ 4 / (C.S y).base_valuation (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1
  have hE := main_result_generalized hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1
  obtain ⟨h_theta_3, iterated_deriv_eq, one_le_h, h_coeff_vanishes_4⟩ := h1
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := sub_equiv_inductive_4.eq
    rwa [Fin.sum_univ_four] at this
  have kernel_nonzero_3 := sub_equiv_inductive_4.ne
  have is_homogeneous : lam D (sorted_index_map ((C.S y).w d) u) ≠ 0 := fun h => hL (by rw [← h_theta_3, h, Valuation.map_zero])
  intro b hb h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact valuation_bound_symmetric_function (C.S y) d u Θ hsum kernel_nonzero_3 hΘ h_int_part_zero h2 hE.1 iterated_deriv_eq is_homogeneous one_le_h h_coeff_vanishes_4 h3
  · have theta_series_eq : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    have hm := valuation_bound_symmetric_function (C.S y) d                   (swap_last_two u) Θ
      (by show u 2 + u 3 + u 0 + u 1 = 0; linear_combination hsum)
      (fun j => by fin_cases j <;> exact kernel_nonzero_3 _) hΘ h_int_part_zero h2
      (by
        show (C.S y).base_valuation (u 2 + u 3) < _
        rw [theta_series_eq, Valuation.map_neg, max_valuation_swap_invariant]
        exact hE.1)
      (by
        show (C.S y).w d (u 2 + u 3) < _
        rw [theta_series_eq, Valuation.map_neg, max_valuation_swap_invariant]
        exact iterated_deriv_eq)
      (by
        rw [valuation_swap_commutes, lam_swap_antisymmetry                       D _
          (preserves_nonzero_valuation_injectivity_and_permutation_symmetry _ u kernel_nonzero_3 1) (preserves_nonzero_valuation_injectivity_and_permutation_symmetry         _ u kernel_nonzero_3 3)]
        exact neg_ne_zero.2 is_homogeneous)
      (by rw [valuation_swap_commutes]; exact                      h_coeff_vanishes_4)
      (by rw [valuation_swap_commutes, swap_involution_valuation_injectivity_and_permutation_symmetry];                   exact one_le_h)
      (by rw [valuation_swap_commutes]; exact                      h3)
    rw [valuation_swap_commutes] at hm
    exact hm

theorem approximate_derivation_sends_zero_to_zero {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : approximation_sequence 2 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero] at h1
  have h2 : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h1 zero_le')
  linear_combination -h2

theorem additive_map_one_valuation_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : approximation_sequence 2 w δ) : w (δ 1) ≤ w 2 := by
  have h1 := h.mul 1 1
  simp only [one_mul, map_one, mul_one] at h1
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg, Nat.cast_ofNat] at h1

theorem additive_map_sum_valuation_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : approximation_sequence 2 w δ) {x y z : F} (hs : x + y + z + 1 = 0) (hx : w x ≤ 1) (hy : w y ≤ 1)
    (hz : w z ≤ 1) : w (δ x + δ y + δ z) ≤ w 2 := by
  have h2 : ∀ a b : F, w a ≤ 1 → w b ≤ 1 → w (δ (a + b) - δ a - δ b) ≤ w 2 := fun a b ha hb => by
    have := h.add a b
    rw [Nat.cast_ofNat] at this
    exact this.trans (mul_le_of_le_one_right' (max_le ha hb))
  have hxy : w (x + y) ≤ 1 := (w.map_add x y).trans (max_le hx hy)
  have hxyz : w (x + y + z) ≤ 1 := (w.map_add _ z).trans (max_le hxy hz)
  have e1 := h2 _ _ hxyz (le_of_eq (map_one w))
  have e2 := h2 _ _ hxy hz
  have ratio_bilinear_derivation_difference := h2 _ _ hx hy
  have bounded_rational_projection_from_linear_map := additive_map_one_valuation_bound h
  rw [hs, approximate_derivation_sends_zero_to_zero h] at e1
  have key : δ x + δ y + δ z = -(0 - δ (x + y + z) - δ 1) - (δ (x + y + z) - δ (x + y) - δ z) -
      (δ (x + y) - δ x - δ y) - δ 1 := by ring
  rw [key]
  refine w.map_sub_le (w.map_sub_le (w.map_sub_le ?_ e2) ratio_bilinear_derivation_difference) bounded_rational_projection_from_linear_map
  rw [Valuation.map_neg]; exact e1

theorem multiplicative_valuation_injectivity_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g * h) = derivative_ratio_valuation_dichotomy_main D g + derivative_ratio_valuation_dichotomy_main D h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem symbol_product_levinson_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : approximation_sequence 2 w δ) {g1 g2 k : F}
    (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D k) := by
  have e : symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k =
      (δ (g1 * g2) - g1 * δ g2 - g2 * δ g1) / (g1 * g2) * derivative_ratio_valuation_dichotomy_main D k := by
    unfold symbol derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, map_mul]
  refine mul_le_mul' ?_ le_rfl
  have hm := h.mul g1 g2
  rw [Nat.cast_ofNat] at hm
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero h1 h2)), map_mul]
  exact hm

theorem symbol_one_levinson_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : approximation_sequence 2 w δ) (k : F) :
    w (symbol D δ 1 k) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D k) := by
  have e : symbol D δ 1 k = δ 1 * derivative_ratio_valuation_dichotomy_main D k := by
    unfold symbol derivative_ratio_valuation_dichotomy_main
    rw [Derivation.map_one_eq_zero]
    ring
  rw [e, map_mul]
  exact mul_le_mul' (additive_map_one_valuation_bound h) le_rfl

theorem symbol_antisymmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g k : F) : symbol D δ g k = -symbol D δ k g := by
  unfold symbol
  rw [mul_comm k g]
  ring

theorem symbol_vanishing_diagonal {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : symbol D δ g g = 0 := by
  unfold symbol
  ring

theorem symbol_difference_under_perturbation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (exists_lift_with_decomposition : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    w (delta_symbol_half D δ' g k - delta_symbol_half D δ g k) ≤ max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D k)) := by
  have h2 : (2 : F) ≠ 0 := fun h => exists_lift_with_decomposition (by rw [h, map_zero])
  have e : delta_symbol_half D δ' g k - delta_symbol_half D δ g k = ((δ' g - δ g - φ * D g) / g * derivative_ratio_valuation_dichotomy_main D k -
      (δ' k - δ k - φ * D k) / k * derivative_ratio_valuation_dichotomy_main D g) / 2 := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main; field_simp; ring
  have hq : ∀ x, x ≠ 0 → w ((δ' x - δ x - φ * D x) / x) ≤ w 2 := fun x hx => by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]; exact hc x
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_lift_with_decomposition)]
  apply w.map_sub_le
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_right _ _) (hq g hg)
  · rw [map_mul, mul_comm]; exact mul_le_mul' (le_max_left _ _) (hq k hk)

theorem witt_function_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (exists_lift_with_decomposition : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v : Fin 4 → F) (boolean_component_weight : ∀ i, v i ≠ 0) :
    w (delta_ratio_over_lam D δ' v - delta_ratio_over_lam D δ v) ≤ max 1 (w (ratio_over_lam D v)) := by
  unfold delta_ratio_over_lam ratio_over_lam lam
  by_cases hl : derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) = 0
  · simp [hl]
  have hp : 0 < w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  rw [← sub_div, map_div₀, map_div₀, div_le_iff₀ hp]
  refine (symbol_difference_under_perturbation D φ exists_lift_with_decomposition hc (div_ne_zero (boolean_component_weight 0) (boolean_component_weight 1))
    (div_ne_zero (boolean_component_weight 1) (boolean_component_weight 3))).trans (max_le ?_ ?_)
  · calc w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) = w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) / w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) *
          w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) := (div_mul_cancel₀ _ hp.ne').symm
      _ ≤ _ := mul_le_mul' (le_max_right _ _) le_rfl
  · calc w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) = 1 * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) := (one_mul _).symm
      _ ≤ _ := mul_le_mul' (le_max_left _ _) le_rfl

theorem witt_function_swap_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : approximation_sequence 2 w δ) (exists_lift_with_decomposition : w 2 ≠ 0)
    (v v' : Fin 4 → F) (boolean_component_weight : ∀ i, v i ≠ 0) (h0 : v' 0 = v 1) (h1 : v' 1 = v 0) (h3 : v' 3 = v 3)
    (ht : w (ratio_over_lam D v) < 1) : w (delta_ratio_over_lam D δ v) ≤ max 1 (w (delta_ratio_over_lam D δ v')) := by
  have h2 : (2 : F) ≠ 0 := fun h => exists_lift_with_decomposition (by rw [h, map_zero])
  have hg : v 0 / v 1 ≠ 0 := div_ne_zero (boolean_component_weight 0) (boolean_component_weight 1)
  have hk : v 1 / v 3 ≠ 0 := div_ne_zero (boolean_component_weight 1) (boolean_component_weight 3)
  have eg : v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
  have eval2_hom_from_base : v' 1 / v' 3 = v 0 / v 1 * (v 1 / v 3) := by
    rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (boolean_component_weight 1)]
  unfold delta_ratio_over_lam lam at ⊢
  unfold ratio_over_lam lam at ht
  rw [eg, eval2_hom_from_base]
  generalize v 0 / v 1 = g at hg ht ⊢
  generalize v 1 / v 3 = k at hk ht ⊢
  by_cases hl : derivative_ratio_valuation_dichotomy_main D k = 0
  · simp [hl]
  have hp : 0 < w (derivative_ratio_valuation_dichotomy_main D k) := (Valuation.pos_iff w).2 hl
  have hgk := multiplicative_valuation_injectivity_and_permutation_symmetry D hg hk
  have divisibility_property_for_object : w (derivative_ratio_valuation_dichotomy_main D g) < w (derivative_ratio_valuation_dichotomy_main D k) := by
    rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have h_w_eq_5 : w (derivative_ratio_valuation_dichotomy_main D (g * k)) = w (derivative_ratio_valuation_dichotomy_main D k) := by
    rw [hgk]; exact w.map_add_eq_of_lt_right divisibility_property_for_object
  have h_nonzero_2 : derivative_ratio_valuation_dichotomy_main D (g * k) ≠ 0 := by
    intro e; rw [e, map_zero] at h_w_eq_5; exact hl ((Valuation.zero_iff w).1 h_w_eq_5.symm)
  have A1 := symbol_product_levinson_bound D h (inv_ne_zero hg) hg (mul_ne_zero hg hk)
  have A2 := symbol_one_levinson_bound D h (g * k)
  have coeff_map_ideal_image := symbol_product_levinson_bound D h hg hk hg
  rw [inv_mul_cancel₀ hg] at A1
  rw [symbol_vanishing_diagonal, symbol_antisymmetry D δ k g] at coeff_map_ideal_image
  have exponential_bound_k_bounded_field_degree_framework : delta_symbol_half D δ g k + delta_symbol_half D δ g⁻¹ (g * k) = (symbol D δ 1 (g * k) -
      (symbol D δ 1 (g * k) - symbol D δ g⁻¹ (g * k) - symbol D δ g (g * k)) +
      (symbol D δ (g * k) g - 0 - -symbol D δ g k)) / 2 := by
    unfold delta_symbol_half
    rw [symbol_antisymmetry D δ g (g * k)]
    ring
  have hE : w (delta_symbol_half D δ g k + delta_symbol_half D δ g⁻¹ (g * k)) ≤ w (derivative_ratio_valuation_dichotomy_main D k) := by
    rw [exponential_bound_k_bounded_field_degree_framework, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_lift_with_decomposition)]
    refine le_trans ?_ (le_of_eq (mul_comm (w 2) _))
    have hb : w 2 * w (derivative_ratio_valuation_dichotomy_main D (g * k)) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D k) := by rw [h_w_eq_5]
    have hc : w 2 * w (derivative_ratio_valuation_dichotomy_main D g) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D k) := mul_le_mul' le_rfl divisibility_property_for_object.le
    exact w.map_add_le (w.map_sub_le (A2.trans hb) (A1.trans hb)) (coeff_map_ideal_image.trans hc)
  have eq : delta_symbol_half D δ g k / derivative_ratio_valuation_dichotomy_main D k = (delta_symbol_half D δ g k + delta_symbol_half D δ g⁻¹ (g * k)) / derivative_ratio_valuation_dichotomy_main D k -
      delta_symbol_half D δ g⁻¹ (g * k) / derivative_ratio_valuation_dichotomy_main D (g * k) * (derivative_ratio_valuation_dichotomy_main D (g * k) / derivative_ratio_valuation_dichotomy_main D k) := by
    field_simp; ring
  rw [eq]
  refine (w.map_sub _ _).trans (max_le_max ?_ ?_)
  · rw [map_div₀, div_le_one₀ hp]; exact hE
  · rw [map_mul, map_div₀ w (derivative_ratio_valuation_dichotomy_main D (g * k)), h_w_eq_5, div_self hp.ne', mul_one]

theorem witt_function_transform_equivalence {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : approximation_sequence 2 w δ) (exists_lift_with_decomposition : w 2 ≠ 0)
    (v : Fin 4 → F) (boolean_component_weight : ∀ i, v i ≠ 0) (hs : v 0 + v 1 + v 2 + v 3 = 0)
    (he : ∀ i, w (v i) = w (v 3)) (ht : w (ratio_over_lam D v) ≤ 1) :
    w (delta_ratio_over_lam D δ v) ≤ max 1 (w (delta_ratio_over_lam D δ (swap_last_two v))) ∧
      w (delta_ratio_over_lam D δ (swap_last_two v)) ≤ max 1 (w (delta_ratio_over_lam D δ v)) := by
  have h2 : (2 : F) ≠ 0 := fun h => exists_lift_with_decomposition (by rw [h, map_zero])
  have idempotent_commutes_with_a : delta_ratio_over_lam D δ (swap_last_two v) = delta_symbol_half D δ (v 2 / v 3) (v 3 / v 1) / derivative_ratio_valuation_dichotomy_main D (v 3 / v 1) := rfl
  have e1 : v 3 / v 1 = (v 1 / v 3)⁻¹ := (inv_div _ _).symm
  have e0 : v 0 / v 1 = v 0 / v 3 * (v 1 / v 3)⁻¹ := by
    rw [inv_div, div_mul_div_comm, mul_comm (v 3) (v 1), mul_div_mul_right _ _ (boolean_component_weight 3)]
  have hs' : v 0 / v 3 + v 1 / v 3 + v 2 / v 3 + 1 = 0 := by
    field_simp [boolean_component_weight 3]; linear_combination hs
  have hw : ∀ i, w (v i / v 3) = 1 := fun i => by
    rw [map_div₀, he i, div_self ((Valuation.ne_zero_iff w).2 (boolean_component_weight 3))]
  have hx0 : v 0 / v 3 ≠ 0 := div_ne_zero (boolean_component_weight 0) (boolean_component_weight 3)
  have hy0 : v 1 / v 3 ≠ 0 := div_ne_zero (boolean_component_weight 1) (boolean_component_weight 3)
  have norm_nonneg_z : v 2 / v 3 ≠ 0 := div_ne_zero (boolean_component_weight 2) (boolean_component_weight 3)
  have hx1 := hw 0
  have hy1 := hw 1
  have coordinate_satisfies_H := hw 2
  unfold ratio_over_lam lam at ht
  rw [idempotent_commutes_with_a]
  unfold delta_ratio_over_lam lam
  rw [e1, e0]
  rw [e0] at ht
  generalize v 0 / v 3 = x at hx0 hx1 hs' ht ⊢
  generalize v 1 / v 3 = y at hy0 hy1 hs' ht ⊢
  generalize v 2 / v 3 = z at norm_nonneg_z coordinate_satisfies_H hs' ht ⊢
  have open_immersion_iso : derivative_ratio_valuation_dichotomy_main D y⁻¹ = -derivative_ratio_valuation_dichotomy_main D y := by
    have := multiplicative_valuation_injectivity_and_permutation_symmetry D hy0 (inv_ne_zero hy0)
    rw [mul_inv_cancel₀ hy0] at this
    have h1 : derivative_ratio_valuation_dichotomy_main D 1 = 0 := by unfold derivative_ratio_valuation_dichotomy_main; rw [Derivation.map_one_eq_zero, zero_div]
    linear_combination -this + h1
  rw [open_immersion_iso]
  by_cases hl : derivative_ratio_valuation_dichotomy_main D y = 0
  · simp [hl]
  have hp : 0 < w (derivative_ratio_valuation_dichotomy_main D y) := (Valuation.pos_iff w).2 hl
  have hD : D x + D y + D z = 0 := by
    have := congrArg D hs'
    rw [map_add, map_add, map_add, Derivation.map_one_eq_zero, map_zero] at this
    linear_combination this
  have hxy := multiplicative_valuation_injectivity_and_permutation_symmetry D (mul_ne_zero hx0 (inv_ne_zero hy0)) hy0
  rw [inv_mul_cancel_right₀ hy0] at hxy
  have hwx : w (derivative_ratio_valuation_dichotomy_main D x) ≤ w (derivative_ratio_valuation_dichotomy_main D y) := by
    rw [hxy]
    refine w.map_add_le ?_ le_rfl
    rw [map_div₀, div_le_one₀ hp] at ht
    exact ht
  have hwz : w (derivative_ratio_valuation_dichotomy_main D z) ≤ w (derivative_ratio_valuation_dichotomy_main D y) := by
    have int_mv_polynomial_eval : derivative_ratio_valuation_dichotomy_main D z = -(x * derivative_ratio_valuation_dichotomy_main D x + y * derivative_ratio_valuation_dichotomy_main D y) / z := by
      unfold derivative_ratio_valuation_dichotomy_main; field_simp; linear_combination hD
    rw [int_mv_polynomial_eval, map_div₀, coordinate_satisfies_H, div_one, Valuation.map_neg]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, hx1, one_mul]; exact hwx
    · rw [map_mul, hy1, one_mul]
  have sl2_triple_module_conversion := symbol_product_levinson_bound D h hx0 (inv_ne_zero hy0) hy0
  have etale_lifting := symbol_product_levinson_bound D h hy0 (inv_ne_zero hy0) hy0
  have complex_p_adic_instances := symbol_product_levinson_bound D h hy0 (inv_ne_zero hy0) norm_nonneg_z
  rw [mul_inv_cancel₀ hy0, symbol_vanishing_diagonal] at etale_lifting
  rw [mul_inv_cancel₀ hy0] at complex_p_adic_instances
  have S1 := symbol_one_levinson_bound D h y
  have kth_power_subalgebra_galois_action := symbol_one_levinson_bound D h z
  have integrality_adjoint_kernel : x * symbol D δ x y + z * symbol D δ z y = (δ x + δ y + δ z) * derivative_ratio_valuation_dichotomy_main D y := by
    have rep_zero_witness : D x = -D y - D z := by linear_combination hD
    unfold symbol derivative_ratio_valuation_dichotomy_main
    rw [rep_zero_witness]
    field_simp
    ring
  have integrality_adjoint_kernel_2 : w ((δ x + δ y + δ z) * derivative_ratio_valuation_dichotomy_main D y) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D y) := by
    rw [map_mul]
    exact mul_le_mul' (additive_map_sum_valuation_bound h hs' hx1.le hy1.le coordinate_satisfies_H.le) le_rfl
  have inverse_complexity_factor : x * (delta_symbol_half D δ (x * y⁻¹) y / derivative_ratio_valuation_dichotomy_main D y) + z * (delta_symbol_half D δ z y⁻¹ / -derivative_ratio_valuation_dichotomy_main D y) =
      ((δ x + δ y + δ z) * derivative_ratio_valuation_dichotomy_main D y + x * (symbol D δ (x * y⁻¹) y - symbol D δ x y -
        symbol D δ y⁻¹ y) + x * symbol D δ 1 y - x * (symbol D δ 1 y - 0 - symbol D δ y⁻¹ y) +
        z * symbol D δ 1 z - z * (symbol D δ 1 z - symbol D δ y z - symbol D δ y⁻¹ z)) /
        (2 * derivative_ratio_valuation_dichotomy_main D y) := by
    rw [← integrality_adjoint_kernel]
    unfold delta_symbol_half
    rw [symbol_antisymmetry D δ z y⁻¹, symbol_antisymmetry D δ y z]
    field_simp
    ring
  have hR : w (x * (delta_symbol_half D δ (x * y⁻¹) y / derivative_ratio_valuation_dichotomy_main D y) + z * (delta_symbol_half D δ z y⁻¹ / -derivative_ratio_valuation_dichotomy_main D y)) ≤ 1 := by
    rw [inverse_complexity_factor, map_div₀, div_le_one₀ (by rw [map_mul]; exact mul_pos (zero_lt_iff.2 exists_lift_with_decomposition) hp),
      map_mul]
    have hb : w 2 * w (derivative_ratio_valuation_dichotomy_main D z) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D y) := mul_le_mul' le_rfl hwz
    have hxm : ∀ t, w t ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D y) → w (x * t) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D y) := fun t ht' => by
      rw [map_mul, hx1, one_mul]; exact ht'
    have obtain_decomp : ∀ t, w t ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D y) → w (z * t) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D y) := fun t ht' => by
      rw [map_mul, coordinate_satisfies_H, one_mul]; exact ht'
    refine w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le (w.map_add_le integrality_adjoint_kernel_2
      (hxm _ sl2_triple_module_conversion)) (hxm _ S1)) (hxm _ etale_lifting)) (obtain_decomp _ (kth_power_subalgebra_galois_action.trans hb))) (obtain_decomp _ (complex_p_adic_instances.trans hb))
  constructor
  · have ex : delta_symbol_half D δ (x * y⁻¹) y / derivative_ratio_valuation_dichotomy_main D y = x⁻¹ * ((x * (delta_symbol_half D δ (x * y⁻¹) y / derivative_ratio_valuation_dichotomy_main D y) +
        z * (delta_symbol_half D δ z y⁻¹ / -derivative_ratio_valuation_dichotomy_main D y)) - z * (delta_symbol_half D δ z y⁻¹ / -derivative_ratio_valuation_dichotomy_main D y)) := by
      field_simp; ring
    rw [ex, map_mul, map_inv₀, hx1, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, coordinate_satisfies_H, one_mul]
  · have int_mv_polynomial_eval : delta_symbol_half D δ z y⁻¹ / -derivative_ratio_valuation_dichotomy_main D y = z⁻¹ * ((x * (delta_symbol_half D δ (x * y⁻¹) y / derivative_ratio_valuation_dichotomy_main D y) +
        z * (delta_symbol_half D δ z y⁻¹ / -derivative_ratio_valuation_dichotomy_main D y)) - x * (delta_symbol_half D δ (x * y⁻¹) y / derivative_ratio_valuation_dichotomy_main D y)) := by
      field_simp; ring
    rw [int_mv_polynomial_eval, map_mul, map_inv₀, coordinate_satisfies_H, inv_one, one_mul]
    refine (w.map_sub _ _).trans (max_le_max hR ?_)
    rw [map_mul, hx1, one_mul]

theorem derivation_inverse_negation_valuation_injectivity_and_permutation_symmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : derivative_ratio_valuation_dichotomy_main D g⁻¹ = -derivative_ratio_valuation_dichotomy_main D g := by
  have := multiplicative_valuation_injectivity_and_permutation_symmetry D hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at this
  have h1 : derivative_ratio_valuation_dichotomy_main D 1 = 0 := by unfold derivative_ratio_valuation_dichotomy_main; rw [Derivation.map_one_eq_zero, zero_div]
  linear_combination -this + h1

theorem valuation_bound_transfer_approx {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (φ : F) (exists_lift_with_decomposition : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v : Fin 4 → F) (boolean_component_weight : ∀ i, v i ≠ 0)
    (ht : w (ratio_over_lam D v) ≤ 1) (hd : w (delta_ratio_over_lam D δ' v) ≤ 1) : w (delta_ratio_over_lam D δ v) ≤ 1 := by
  have h1 := witt_function_difference_bound D φ exists_lift_with_decomposition hc v boolean_component_weight
  rw [max_eq_left ht] at h1
  have e : delta_ratio_over_lam D δ v = delta_ratio_over_lam D δ' v - (delta_ratio_over_lam D δ' v - delta_ratio_over_lam D δ v) := by ring
  rw [e]
  exact w.map_sub_le hd h1

theorem valuation_bound_transfer_permuted {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ δ' : F → F} (h : approximation_sequence 2 w δ) (φ : F)
    (exists_lift_with_decomposition : w 2 ≠ 0) (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (v v' : Fin 4 → F)
    (boolean_component_weight : ∀ i, v i ≠ 0) (hv' : ∀ i, v' i ≠ 0) (h0 : v' 0 = v 1) (h1 : v' 1 = v 0)
    (h3 : v' 3 = v 3) (ht : w (ratio_over_lam D v) < 1) (hd : w (delta_ratio_over_lam D δ' v') ≤ 1) : w (delta_ratio_over_lam D δ v) ≤ 1 := by
  by_cases hl : derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) = 0
  · unfold delta_ratio_over_lam lam; rw [hl, div_zero, map_zero]; exact zero_le'
  have hp : 0 < w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) := (Valuation.pos_iff w).2 hl
  have hg : v 0 / v 1 ≠ 0 := div_ne_zero (boolean_component_weight 0) (boolean_component_weight 1)
  have hk : v 1 / v 3 ≠ 0 := div_ne_zero (boolean_component_weight 1) (boolean_component_weight 3)
  have divisibility_property_for_object : w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) < w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) := by
    unfold ratio_over_lam lam at ht; rw [map_div₀, div_lt_one₀ hp] at ht; exact ht
  have ht' : w (ratio_over_lam D v') ≤ 1 := by
    have eg : v' 0 / v' 1 = (v 0 / v 1)⁻¹ := by rw [h0, h1, inv_div]
    have eval2_hom_from_base : v' 1 / v' 3 = v 0 / v 1 * (v 1 / v 3) := by
      rw [h1, h3, div_mul_div_comm, mul_comm (v 1) (v 3), mul_div_mul_right _ _ (boolean_component_weight 1)]
    unfold ratio_over_lam lam
    rw [eg, eval2_hom_from_base, derivation_inverse_negation_valuation_injectivity_and_permutation_symmetry D hg, multiplicative_valuation_injectivity_and_permutation_symmetry D hg hk, map_div₀,
      Valuation.map_neg, w.map_add_eq_of_lt_right divisibility_property_for_object]
    exact (div_le_one₀ hp).2 divisibility_property_for_object.le
  have hj' := valuation_bound_transfer_approx D φ exists_lift_with_decomposition hc v' hv' ht' hd
  exact (witt_function_swap_bound D h exists_lift_with_decomposition v v' boolean_component_weight h0 h1 h3 ht).trans (max_le le_rfl hj')

theorem power_bound_max_interpolation {a j integrated_counting_function t c : Γ} (hj : j ≤ max integrated_counting_function (max 1 t))
    (hA : a ^ 2 * integrated_counting_function ^ 14 ≤ c) (hT : a ^ 2 * t ^ 14 ≤ c) (ha : a ^ 2 ≤ c) :
    a ^ 2 * j ^ 14 ≤ c := by
  rcases le_max_iff.1 hj with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hA
  · rcases le_max_iff.1 h with h | h
    · exact (mul_le_mul' le_rfl (pow_le_one' h 14)).trans (by rw [mul_one]; exact ha)
    · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 14)).trans hT

theorem valuation_power_upper_bound {X s Θ two : Γ} (hX : X ≤ max (two ^ 7 * Θ ^ 4 / s ^ 3) (Θ ^ 7))
    (h1 : Θ ≤ s) (h2 : Θ ≤ two) (h0 : Θ ≠ 0) (h21 : two < 1) : X ^ 2 ≤ two ^ 7 := by
  have h_defect_lower_bound : Θ ≤ 1 := h2.trans h21.le
  have hs : 0 < s := lt_of_lt_of_le (zero_lt_iff.2 h0) h1
  have hA : two ^ 7 * Θ ^ 4 / s ^ 3 ≤ two ^ 7 := by
    rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hs.ne'))]
    refine mul_le_mul' le_rfl ?_
    calc Θ ^ 4 = Θ ^ 3 * Θ := pow_succ _ _
      _ ≤ s ^ 3 * 1 := mul_le_mul' (pow_le_pow_left' h1 3) h_defect_lower_bound
      _ = s ^ 3 := mul_one _
  have hX' : X ≤ two ^ 7 := hX.trans (max_le hA (pow_le_pow_left' h2 7))
  have h_pow_le_one_2 : two ^ 7 ≤ 1 := pow_le_one' h21.le 7
  calc X ^ 2 = X * X := sq X
    _ ≤ two ^ 7 * 1 := mul_le_mul' hX' (hX'.trans h_pow_le_one_2)
    _ = two ^ 7 := mul_one _

theorem valuation_lift_to_normalized {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F)
    (h : S.w d ((v 0 / v 1) ^ 2 * delta_ratio_over_lam D δ v ^ 14) ≤ max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.base_valuation ((v 0 / v 1) ^ 2 * delta_ratio_over_lam D δ v ^ 14) ≤ max (S.base_valuation 2 ^ 7) (S.base_valuation (v 0 / v 1) ^ 2) := by
  rcases le_max_iff.1 h with h | h
  · rw [← map_pow] at h
    exact le_max_of_le_left (by rw [← map_pow]; exact derivation_weight_monotone_valuation_map_and_derivation_transfer S d h)
  · rw [← map_pow] at h
    exact le_max_of_le_right (by rw [← map_pow]; exact derivation_weight_monotone_valuation_map_and_derivation_transfer S d h)

theorem valuation_derivation_unit_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F)
    (hv1 : v 1 ≠ 0) (he : S.base_valuation (v 0) = S.base_valuation (v 1)) (h21 : S.base_valuation 2 < 1)
    (h : S.w d ((v 0 / v 1) ^ 2 * delta_ratio_over_lam D δ v ^ 14) ≤ max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.base_valuation (delta_ratio_over_lam D δ v) ≤ 1 := by
  have h' := valuation_lift_to_normalized S d δ v h
  have e1 : S.base_valuation (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, map_pow, e1, one_pow, one_mul,
    max_eq_right (pow_le_one' h21.le 7)] at h'
  by_contra hc
  exact absurd h' (not_le.2 (one_lt_pow' (not_le.1 hc) (by norm_num)))

theorem valuation_strict_inequality_from_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} (v : Fin 4 → F) {Θ : Γ} (hv1 : v 1 ≠ 0)
    (he : w (v 0) = w (v 1)) (h21 : w 2 < 1) (h1 : Θ ≤ w (v 1 / v 3)) (h2 : Θ ≤ w 2)
    (h0 : Θ ≠ 0) (hG : w (v 0 / v 1 * ratio_over_lam D v ^ 7) ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (v 1 / v 3) ^ 3) (Θ ^ 7)) : w (ratio_over_lam D v) < 1 := by
  have h := valuation_power_upper_bound hG h1 h2 h0 h21
  have e1 : w (v 0 / v 1) = 1 := by
    rw [map_div₀, he, div_self ((Valuation.ne_zero_iff _).2 hv1)]
  rw [map_mul, map_pow, e1, one_mul, ← pow_mul] at h
  by_contra hc
  have h7 : (1 : Γ) ≤ w 2 ^ 7 := by
    calc (1 : Γ) = 1 ^ (7 * 2) := (one_pow _).symm
      _ ≤ w (ratio_over_lam D v) ^ (7 * 2) := pow_le_pow_left' (not_lt.1 hc) _
      _ ≤ _ := h
  exact absurd h7 (not_le.2 (pow_lt_one' h21 (by norm_num)))

theorem valuation_direction_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (v : Fin 4 → F) (boolean_component_weight : ∀ i, v i ≠ 0)
    {Θ : Γ} (exists_lift_with_decomposition : S.base_valuation 2 ≠ 0) (h21 : S.base_valuation 2 < 1) (h1 : Θ ≤ S.base_valuation (v 1 / v 3))
    (h2 : Θ ≤ S.base_valuation 2) (h0 : Θ ≠ 0)
    (hG : S.base_valuation (v 0 / v 1 * ratio_over_lam D v ^ 7) ≤
      max (S.base_valuation 2 ^ 7 * Θ ^ 4 / S.base_valuation (v 1 / v 3) ^ 3) (Θ ^ 7))
    (hd : S.w d ((v 0 / v 1) ^ 2 * delta_ratio_over_lam D (S.δ d) v ^ 14) ≤
      max (S.w d 2 ^ 7) (S.w d (v 0 / v 1) ^ 2)) :
    S.base_valuation ((v 0 / v 1) ^ 2 * delta_ratio_over_lam D S.δ0 v ^ 14) ≤ max (S.base_valuation 2 ^ 7) (S.base_valuation (v 0 / v 1) ^ 2) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hA := valuation_lift_to_normalized S d (S.δ d) v hd
  have hT := valuation_power_upper_bound hG h1 h2 h0 h21
  have hj := witt_function_difference_bound D φ exists_lift_with_decomposition hc v boolean_component_weight
  have hj' : S.base_valuation (delta_ratio_over_lam D S.δ0 v) ≤ max (S.base_valuation (delta_ratio_over_lam D (S.δ d) v)) (max 1 (S.base_valuation (ratio_over_lam D v))) := by
    have e : delta_ratio_over_lam D S.δ0 v = delta_ratio_over_lam D (S.δ d) v - (delta_ratio_over_lam D (S.δ d) v - delta_ratio_over_lam D S.δ0 v) := by ring
    rw [e]
    exact (S.base_valuation.map_sub _ _).trans (max_le_max le_rfl hj)
  rw [map_mul, map_pow, map_pow] at hA ⊢
  rw [map_mul, map_pow, mul_pow, ← pow_mul, show 7 * 2 = 14 from rfl] at hT
  exact power_bound_max_interpolation hj' hA (hT.trans (le_max_left _ _)) (le_max_right _ _)

theorem valuation_power_from_unit_bound {K F : Type} [Field F] {w : Valuation F Γ} [Field K]
    [Algebra K F] {D : Derivation K F F} {δ : F → F} (v : Fin 4 → F) (h : w (delta_ratio_over_lam D δ v) ≤ 1) :
    w ((v 0 / v 1) ^ 2 * delta_ratio_over_lam D δ v ^ 14) ≤ max (w 2 ^ 7) (w (v 0 / v 1) ^ 2) := by
  rw [map_mul, map_pow, map_pow]
  exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h 14)).trans_eq (mul_one _))

theorem valuation_symmetric_function_surjective {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (f : Fin 4 → Fin 4) (hf : Function.Surjective f) : norm_sup w (v ∘ f) = norm_sup w v := by
  unfold norm_sup
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i))
    (Finset.mem_univ (f i))) (Finset.sup_le fun i _ => ?_)
  obtain ⟨j, rfl⟩ := hf i
  exact Finset.le_sup (f := fun j => w ((v ∘ f) j)) (Finset.mem_univ j)

theorem swap_function_explicit {F : Type} (v : Fin 4 → F) :
    swap_last_two v = v ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

theorem valuation_symmetric_swap_invariant {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    norm_sup w (swap_last_two v) = norm_sup w v := by
  rw [swap_function_explicit]
  exact valuation_symmetric_function_surjective w v _ (by decide)

theorem valuation_component_upper_bound {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (i : Fin 4) : w (v i) ≤ norm_sup w v :=
  Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)

theorem valuation_sum_dominance_valuation_injectivity_and_permutation_symmetry {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w b = w a := by
  rcases lt_trichotomy (w b) (w a) with hl | he | hg
  · rw [w.map_add_eq_of_lt_left hl] at h; exact absurd h (lt_irrefl _)
  · exact he
  · rw [w.map_add_eq_of_lt_right hg] at h; exact absurd (h.trans hg) (lt_irrefl _)

theorem valuation_direction_order_preserving {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.base_valuation g < S.base_valuation h) : S.w d g < S.w d h := by
  by_contra hc
  exact absurd (derivation_weight_monotone_valuation_map_and_derivation_transfer S d (not_lt.1 hc)) (not_le.2 hgh)

theorem perm_eq_id_when_both_pairs_ordered {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (height_zero_one_bound : ¬ w (u 1) < w (u 0)) (h23 : ¬ w (u 3) < w (u 2)) : sorted_index_map w u = u := by
  unfold sorted_index_map; rw [if_neg height_zero_one_bound, if_neg h23]; rfl

theorem perm_swaps_first_pair {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (height_zero_one_bound : w (u 1) < w (u 0)) (h23 : ¬ w (u 3) < w (u 2)) : sorted_index_map w u = u ∘ swap 0 1 := by
  unfold sorted_index_map; rw [if_pos height_zero_one_bound, if_neg h23]; rfl

theorem perm_swaps_second_pair {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (height_zero_one_bound : ¬ w (u 1) < w (u 0)) (h23 : w (u 3) < w (u 2)) : sorted_index_map w u = u ∘ swap 2 3 := by
  unfold sorted_index_map; rw [if_neg height_zero_one_bound, if_pos h23]; rfl

theorem perm_third_component_stable {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h23 : ¬ w (u 3) < w (u 2)) : sorted_index_map w u 3 = u 3 := by
  unfold sorted_index_map; rw [if_neg h23]; split_ifs <;> rfl

theorem perm_third_component_becomes_second {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h23 : w (u 3) < w (u 2)) : sorted_index_map w u 3 = u 2 := by
  unfold sorted_index_map; rw [if_pos h23]; split_ifs <;> rfl

theorem perm_commutes_with_pair_swap {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    sorted_index_map w (swap_last_two u) = swap_last_two (sorted_index_map w u) := by
  have e0 : swap_last_two u 0 = u 2 := rfl
  have e1 : swap_last_two u 1 = u 3 := rfl
  have e2 : swap_last_two u 2 = u 0 := rfl
  have ratio_bilinear_derivation_difference : swap_last_two u 3 = u 1 := rfl
  unfold sorted_index_map
  rw [e0, e1, e2, ratio_bilinear_derivation_difference]
  funext i
  split_ifs <;> fin_cases i <;> rfl

theorem pair_swap_involutive {F : Type} (v : Fin 4 → F) : swap_last_two (swap_last_two v) = v := by
  funext i; fin_cases i <;> rfl

theorem valuation_bound_for_permuted_tuple {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hs : u 0 + u 1 + u 2 + u 3 = 0) (exists_lift_with_decomposition : S.base_valuation 2 ≠ 0) {Θ : Γ} (hΘ : Θ ≠ 0)
    (mf_height_exponent_bound : Θ ≤ S.base_valuation 2) (hc0 : S.base_valuation (u 2 + u 3) < norm_sup S.base_valuation u)
    (pair_neq_f1 : S.w d (u 0 + u 1) < norm_sup (S.w d) u) (divisibility_claim : S.w d (u 2 + u 3) < norm_sup (S.w d) u)
    (h_diff_on_ball_2 : single_map_equivalence_data D (S.w d) (S.δ d) (sorted_index_map (S.w d) u) Θ)
    (h_coeff_eq_8 : single_map_equivalence_data D (S.w d) (S.δ d) (swap_last_two (sorted_index_map (S.w d) u)) Θ)
    (hG : ∀ b ∈ [sorted_index_map S.base_valuation u, swap_last_two (sorted_index_map S.base_valuation u)], S.base_valuation (b 3) = norm_sup S.base_valuation b →
      S.base_valuation (b 0 / b 1 * ratio_over_lam D b ^ 7) ≤ max (S.base_valuation 2 ^ 7 * Θ ^ 4 / S.base_valuation (b 1 / b 3) ^ 3) (Θ ^ 7))
    (hF : ∀ b ∈ [sorted_index_map S.base_valuation u, swap_last_two (sorted_index_map S.base_valuation u)], S.base_valuation (b 3) = norm_sup S.base_valuation b →
      Θ ≤ S.base_valuation (b 1 / b 3))
    (term_kkkmqk : S.base_valuation (sorted_index_map S.base_valuation u 3) = norm_sup S.base_valuation (sorted_index_map S.base_valuation u)) :
    S.base_valuation ((sorted_index_map S.base_valuation u 0 / sorted_index_map S.base_valuation u 1) ^ 2 * delta_ratio_over_lam D S.δ0 (sorted_index_map S.base_valuation u) ^ 14) ≤
      max (S.base_valuation 2 ^ 7) (S.base_valuation (sorted_index_map S.base_valuation u 0 / sorted_index_map S.base_valuation u 1) ^ 2) := by
  have h21 : S.base_valuation 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hap : approximation_sequence 2 S.base_valuation S.δ0 := S.alpha_idempotent_on_projection
  have h_continuous_on_2 := hG _ (by simp) term_kkkmqk
  have hFc := hF _ (by simp) term_kkkmqk
  have w_analytic_at := hG (swap_last_two (sorted_index_map S.base_valuation u)) (by simp)
  have hFa := hF (swap_last_two (sorted_index_map S.base_valuation u)) (by simp)
  have inv_delta_bound : ∀ a b : Fin 4, Function.Surjective (swap a b) := fun a b => (swap a b).surjective
  have h_delta_not_lt : ¬ S.base_valuation (u 3) < S.base_valuation (u 2) := by
    intro hP
    rw [perm_third_component_becomes_second _ _ hP, sorted_index_map, valuation_symmetric_function_surjective _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at term_kkkmqk
    rw [S.base_valuation.map_add_eq_of_lt_left hP, term_kkkmqk] at hc0
    exact lt_irrefl _ hc0
  have norm_bound_4 : S.base_valuation (u 3) = norm_sup S.base_valuation u := by
    have := term_kkkmqk
    rw [perm_third_component_stable _ _ h_delta_not_lt, sorted_index_map, valuation_symmetric_function_surjective _ _ _
      ((Equiv.surjective _).comp (Equiv.surjective _))] at this
    exact this
  have c_lt_two_pow : S.base_valuation (u 2) = S.base_valuation (u 3) := by
    apply valuation_sum_dominance_valuation_injectivity_and_permutation_symmetry S.base_valuation (a := u 3)
    rw [add_comm, norm_bound_4]; exact hc0
  by_cases hfd : S.w d (u 3) = norm_sup (S.w d) u
  ·
    have h_derivation_kernel : S.w d (u 2) = S.w d (u 3) := by
      apply valuation_sum_dominance_valuation_injectivity_and_permutation_symmetry (S.w d) (a := u 3)
      rw [add_comm, hfd]; exact divisibility_claim
    have h_not_lt : ¬ S.w d (u 3) < S.w d (u 2) := by rw [h_derivation_kernel]; exact lt_irrefl _
    by_cases h_integral_house_bound : S.base_valuation (u 1) < S.base_valuation (u 0)
    · have h_order_preserving := valuation_direction_order_preserving S d h_integral_house_bound
      rw [perm_swaps_first_pair _ _ h_integral_house_bound h_delta_not_lt] at h_continuous_on_2 hFc ⊢
      rw [perm_swaps_first_pair _ _ h_order_preserving h_not_lt] at h_diff_on_ball_2
      have hd := (h_diff_on_ball_2 (by
        rw [valuation_symmetric_function_surjective _ _ _ (inv_delta_bound 0 1)]; exact hfd)).2.2.2.1
      exact valuation_direction_transfer S d _ (fun i => hu _) exists_lift_with_decomposition h21 hFc mf_height_exponent_bound hΘ h_continuous_on_2 hd
    · rw [perm_eq_id_when_both_pairs_ordered _ _ h_integral_house_bound h_delta_not_lt] at h_continuous_on_2 hFc ⊢
      by_cases h_order_preserving : S.w d (u 1) < S.w d (u 0)
      ·
        have he : S.base_valuation (u 0) = S.base_valuation (u 1) := by
          rcases lt_trichotomy (S.base_valuation (u 0)) (S.base_valuation (u 1)) with hl | he | hg
          · exact absurd (valuation_direction_order_preserving S d hl) (not_lt.2 h_order_preserving.le)
          · exact he
          · exact absurd hg h_integral_house_bound
        rw [perm_swaps_first_pair _ _ h_order_preserving h_not_lt] at h_diff_on_ball_2
        have hd := (h_diff_on_ball_2 (by
          rw [valuation_symmetric_function_surjective _ _ _ (inv_delta_bound 0 1)]; exact hfd)).2.2.2.1
        have hj := valuation_derivation_unit_bound S d (S.δ d) (u ∘ swap 0 1) (hu _)
          (show S.base_valuation (u 1) = S.base_valuation (u 0) from he.symm) h21 hd
        have ht := valuation_strict_inequality_from_bound u (hu 1) he h21 hFc mf_height_exponent_bound hΘ h_continuous_on_2
        exact valuation_power_from_unit_bound u (valuation_bound_transfer_permuted D hap φ exists_lift_with_decomposition hc u
          (u ∘ swap 0 1) hu (fun i => hu _) rfl rfl rfl ht hj)
      · rw [perm_eq_id_when_both_pairs_ordered _ _ h_order_preserving h_not_lt] at h_diff_on_ball_2
        have hd := (h_diff_on_ball_2 hfd).2.2.2.1
        exact valuation_direction_transfer S d _ hu exists_lift_with_decomposition h21 hFc mf_height_exponent_bound hΘ h_continuous_on_2 hd
  ·
    have h_weight_lt : S.w d (u 0) = norm_sup (S.w d) u ∧ S.w d (u 1) = norm_sup (S.w d) u := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => S.w d (u i))
      have hi' : norm_sup (S.w d) u = S.w d (u i) := hi
      fin_cases i
      · have := valuation_sum_dominance_valuation_injectivity_and_permutation_symmetry (S.w d) (a := u 0) (b := u 1)
          (by rw [← show norm_sup (S.w d) u = S.w d (u 0) from hi']; exact pair_neq_f1)
        exact ⟨hi'.symm, this.trans hi'.symm⟩
      · have := valuation_sum_dominance_valuation_injectivity_and_permutation_symmetry (S.w d) (a := u 1) (b := u 0)
          (by rw [add_comm, ← show norm_sup (S.w d) u = S.w d (u 1) from hi']; exact pair_neq_f1)
        exact ⟨this.trans hi'.symm, hi'.symm⟩
      · have := valuation_sum_dominance_valuation_injectivity_and_permutation_symmetry (S.w d) (a := u 2) (b := u 3)
          (by rw [← show norm_sup (S.w d) u = S.w d (u 2) from hi']; exact divisibility_claim)
        exact absurd (this.trans hi'.symm) hfd
      · exact absurd hi'.symm hfd
    have center_eq_comap : ∀ i, S.base_valuation (u i) = S.base_valuation (u 3) := by
      have h_val_bound_24 : ∀ j, S.base_valuation (u j) ≤ S.base_valuation (u 3) := fun j => norm_bound_4 ▸ valuation_component_upper_bound _ _ j
      have independent_on_Z : ∀ j, S.w d (u j) = norm_sup (S.w d) u → S.base_valuation (u j) = S.base_valuation (u 3) := fun j hj =>
        le_antisymm (h_val_bound_24 j) (derivation_weight_monotone_valuation_map_and_derivation_transfer S d
          (hj ▸ valuation_component_upper_bound (S.w d) u 3))
      intro i; fin_cases i
      · exact independent_on_Z 0 h_weight_lt.1
      · exact independent_on_Z 1 h_weight_lt.2
      · exact c_lt_two_pow
      · rfl
    have h_integral_house_bound : ¬ S.base_valuation (u 1) < S.base_valuation (u 0) := by
      rw [center_eq_comap 0, center_eq_comap 1]; exact lt_irrefl _
    have h_order_preserving : ¬ S.w d (u 1) < S.w d (u 0) := by
      rw [h_weight_lt.1, h_weight_lt.2]; exact lt_irrefl _
    rw [perm_eq_id_when_both_pairs_ordered _ _ h_integral_house_bound h_delta_not_lt] at h_continuous_on_2 hFc w_analytic_at hFa ⊢
    have bilinear_form_add_left_pointwise_product_bilinear_shift : S.base_valuation (swap_last_two u 3) = norm_sup S.base_valuation (swap_last_two u) := by
      rw [valuation_symmetric_swap_invariant, ← norm_bound_4]; exact center_eq_comap 1
    have h_g_monotone := w_analytic_at bilinear_form_add_left_pointwise_product_bilinear_shift
    have obtain_f_parts := hFa bilinear_form_add_left_pointwise_product_bilinear_shift
    have delta_index_eq_4 : S.base_valuation (u 0) = S.base_valuation (u 1) := (center_eq_comap 0).trans (center_eq_comap 1).symm
    have hypotheses_imply_all_satisfying := valuation_strict_inequality_from_bound (swap_last_two u) (hu 3) c_lt_two_pow h21 obtain_f_parts mf_height_exponent_bound hΘ h_g_monotone
    have htu := valuation_strict_inequality_from_bound u (hu 1) delta_index_eq_4 h21 hFc mf_height_exponent_bound hΘ h_continuous_on_2
    suffices h_val_lt_one_3 : S.base_valuation (delta_ratio_over_lam D S.δ0 (swap_last_two u)) ≤ 1 by
      refine valuation_power_from_unit_bound u ?_
      exact ((witt_function_transform_equivalence D hap exists_lift_with_decomposition u hu hs center_eq_comap htu.le).1).trans (max_le le_rfl h_val_lt_one_3)
    by_cases h_not_lt : S.w d (u 3) < S.w d (u 2)
    · rw [perm_swaps_second_pair _ _ h_order_preserving h_not_lt] at h_coeff_eq_8
      have hd := (h_coeff_eq_8 (by
        rw [valuation_symmetric_swap_invariant, valuation_symmetric_function_surjective _ _ _ (inv_delta_bound 2 3)]
        exact h_weight_lt.2)).2.2.2.1
      have hj := valuation_derivation_unit_bound S d (S.δ d) (swap_last_two (u ∘ swap 2 3)) (hu _)
        (show S.base_valuation (u 3) = S.base_valuation (u 2) from c_lt_two_pow.symm) h21 hd
      exact valuation_bound_transfer_permuted D hap φ exists_lift_with_decomposition hc (swap_last_two u) (swap_last_two (u ∘ swap 2 3))
        (fun i => by
        rw [swap_function_explicit]; exact hu _) (fun i => by
        rw [swap_function_explicit]; exact hu _) rfl rfl rfl hypotheses_imply_all_satisfying hj
    · rw [perm_eq_id_when_both_pairs_ordered _ _ h_order_preserving h_not_lt] at h_coeff_eq_8
      have hd := (h_coeff_eq_8 (by rw [valuation_symmetric_swap_invariant]; exact h_weight_lt.2)).2.2.2.1
      have hj := valuation_derivation_unit_bound S d (S.δ d) (swap_last_two u) (hu _)
        (show S.base_valuation (u 2) = S.base_valuation (u 3) from c_lt_two_pow) h21 hd
      exact valuation_bound_transfer_approx D φ exists_lift_with_decomposition hc (swap_last_two u) (fun i => by
        rw [swap_function_explicit]; exact hu _) hypotheses_imply_all_satisfying.le hj

theorem valuation_bound_propagation_valuation_injectivity_and_permutation_symmetry : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, min_pair_ratio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → valuation_int_part L = 0 → Θ ≠ 0 → valuation_int_part Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).base_valuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [sorted_index_map (C.S y).base_valuation u, swap_last_two (sorted_index_map (C.S y).base_valuation u)], (C.S y).base_valuation (b 3) = norm_sup (C.S y).base_valuation b →
        (C.S y).base_valuation ((b 0 / b 1) ^ 2 * delta_ratio_over_lam D (C.S y).δ0 b ^ 14) ≤ max ((C.S y).base_valuation 2 ^ 7) ((C.S y).base_valuation (b 0 / b 1) ^ 2) := by
  intro has_deriv_g hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1 b hb h3
  have hE := main_result_generalized has_deriv_g hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1
  have h_le_hi := unified_valuation_bounds has_deriv_g hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1
  have h_iso := main_valuation_bound_unified has_deriv_g hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1
  obtain ⟨-, pair_neq_f1, one_le_h, h_coeff_vanishes_4⟩ := h1
  have hu := sub_equiv_inductive_4.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by have := sub_equiv_inductive_4.eq; rwa [Fin.sum_univ_four] at this
  have h_9 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have exists_lift_with_decomposition : (C.S y).base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_9
  have h_log_sum_two_three : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hc0 : (C.S y).base_valuation (u 2 + u 3) < norm_sup (C.S y).base_valuation u := by
    rw [h_log_sum_two_three, Valuation.map_neg]; exact hE.1
  have divisibility_claim : (C.S y).w d (u 2 + u 3) < norm_sup ((C.S y).w d) u := by
    rw [h_log_sum_two_three, Valuation.map_neg]; exact pair_neq_f1
  have hF' := fun b hb h => (h_le_hi.2 b hb h).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact valuation_bound_for_permuted_tuple (C.S y) d u hu hsum exists_lift_with_decomposition hΘ h2 hc0 pair_neq_f1 divisibility_claim one_le_h h_coeff_vanishes_4 h_iso hF' h3
  · have hua : ∀ i, swap_last_two u i ≠ 0 := fun i => by rw [swap_function_explicit]; exact hu _
    have hsa : swap_last_two u 0 + swap_last_two u 1 + swap_last_two u 2 + swap_last_two u 3 = 0 := by
      show u 2 + u 3 + u 0 + u 1 = 0
      linear_combination hsum
    have h_kronecker_lt_2 : (C.S y).base_valuation (swap_last_two u 2 + swap_last_two u 3) < norm_sup (C.S y).base_valuation (swap_last_two u) := by
      rw [valuation_symmetric_swap_invariant]; exact hE.1
    have h_norm_sup_bound_2 : (C.S y).w d (swap_last_two u 0 + swap_last_two u 1) < norm_sup ((C.S y).w d) (swap_last_two u) := by
      rw [valuation_symmetric_swap_invariant]; exact divisibility_claim
    have h_weight_lt_norm : (C.S y).w d (swap_last_two u 2 + swap_last_two u 3) < norm_sup ((C.S y).w d) (swap_last_two u) := by
      rw [valuation_symmetric_swap_invariant]; exact pair_neq_f1
    have hmem : ∀ b, b ∈ [sorted_index_map (C.S y).base_valuation (swap_last_two u), swap_last_two (sorted_index_map (C.S y).base_valuation (swap_last_two u))] →
        b ∈ [sorted_index_map (C.S y).base_valuation u, swap_last_two (sorted_index_map (C.S y).base_valuation u)] := by
      intro b hb
      rw [perm_commutes_with_pair_swap, pair_swap_involutive] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      exact hb.symm
    have := valuation_bound_for_permuted_tuple (C.S y) d (swap_last_two u) hua hsa exists_lift_with_decomposition hΘ h2 h_kronecker_lt_2 h_norm_sup_bound_2 h_weight_lt_norm
      (by rw [perm_commutes_with_pair_swap]; exact h_coeff_vanishes_4)
      (by rw [perm_commutes_with_pair_swap, pair_swap_involutive]; exact one_le_h)
      (fun b hb => h_iso b (hmem b hb)) (fun b hb => hF' b (hmem b hb))
      (by rw [perm_commutes_with_pair_swap]; exact h3)
    rwa [perm_commutes_with_pair_swap] at this

theorem valuation_agrees_when_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) (h : valuation_int_part (S.w d g) = 0) :
    S.w d g = S.base_valuation g := by
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero, Valuation.map_zero]
  have h1 := (Valuation.ne_zero_iff (S.w d)).2 hg
  have h0 := (Valuation.ne_zero_iff S.base_valuation).2 hg
  exact le_antisymm (valuation_map_injective_on_kernel h1 h0 h (S.valuation_int_zero g) (S.size d g).le)
    (valuation_map_injective_on_kernel h0 h1 (S.valuation_int_zero g) h (S.size d g).ge)

theorem valuation_of_two_agrees {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 = S.base_valuation 2 := by
  apply valuation_agrees_when_zero
  have h := S.const d 2
  rwa [map_ofNat] at h

theorem strict_mono_implies_lt {x y : Γ} (hy : y ≠ 0) (h : log_cubed_bound x < log_cubed_bound y) : x < y := by
  by_contra hc
  exact absurd (valuation_map_monotone_valuation_map_and_derivation_transfer hy (not_lt.1 hc)) (not_le.2 h)

theorem directional_valuation_preserves_order {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g h : F}
    (hgh : S.base_valuation g < S.base_valuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hgh
    exact not_lt_zero' hgh
  by_cases hg : g = 0
  · rw [hg, Valuation.map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh)
  apply strict_mono_implies_lt ((Valuation.ne_zero_iff _).2 hh)
  rw [S.size, S.size]
  by_contra hc
  exact absurd (valuation_map_injective_on_kernel ((Valuation.ne_zero_iff _).2 hh)
    ((Valuation.ne_zero_iff _).2 hg) (S.valuation_int_zero h) (S.valuation_int_zero g) (not_lt.1 hc)) (not_le.2 hgh)

theorem division_monotone_right_valuation_injectivity_and_permutation_symmetry {a b : Γ} (n : Γ) (h : a ≤ b) : a / n ≤ b / n := by
  rw [div_eq_inv_mul, div_eq_inv_mul]
  exact mul_le_mul_right h _

theorem division_cancels_le {a b n : Γ} (hn : n ≠ 0) (h : a / n ≤ b / n) : a ≤ b := by
  have h' := mul_le_mul_right h n
  rwa [div_eq_inv_mul, div_eq_inv_mul, mul_inv_cancel_left₀ hn, mul_inv_cancel_left₀ hn] at h'

theorem strict_inequality_transfer_between_valuations {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : u 0 ≠ 0)
    (h : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (S.w d) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (S.w d) u := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.1 h
  have hn : norm_sup (S.w d) u ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu))
    (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 0))))
  have key : ∀ i j, bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u i j < bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u c.1 c.2 →
      bounded_height_framework.valuation_dichotomy_main.pp D (S.w d) u i j < bounded_height_framework.valuation_dichotomy_main.pp D (S.w d) u c.1 c.2 := by
    intro i j hij
    unfold bounded_height_framework.valuation_dichotomy_main.pp at hij ⊢
    have h1 : S.base_valuation (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) <
        S.base_valuation (u c.1 * u c.2 * derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2) ^ 7) := by
      by_contra hh
      exact absurd (division_monotone_right_valuation_injectivity_and_permutation_symmetry (norm_sup S.base_valuation u ^ 2) (not_lt.1 hh)) (not_le.2 hij)
    have h2 := directional_valuation_preserves_order S d h1
    by_contra hle
    exact absurd (division_cancels_le hn (not_lt.1 hle)) (not_le.2 h2)
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm at hc ⊢
  exact lt_of_lt_of_le (max_lt (key 0 1 (lt_of_le_of_lt (le_max_left _ _) hc))
    (key 2 3 (lt_of_le_of_lt (le_max_right _ _) hc)))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem valuation_invariant_under_lam {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    w (lam D (swap_last_two b)) = w (lam D b) := by
  have key : ∀ g : F, D g⁻¹ / g⁻¹ = -(D g / g) := by
    intro g
    by_cases hg : g = 0
    · simp [hg]
    have h := D.leibniz g g⁻¹
    rw [mul_inv_cancel₀ hg, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    rw [div_inv_eq_mul, mul_comm, div_eq_inv_mul]
    linear_combination -h
  have e : swap_last_two b 1 / swap_last_two b 3 = (b 1 / b 3)⁻¹ := by
    rw [inv_div]
    simp [swap_last_two]
  simp only [lam, derivative_ratio_valuation_dichotomy_main]
  rw [e, key, Valuation.map_neg]

theorem swap_tuple_entries_from_original {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)], ∀ i, ∃ j, b i = u j := by
  intro b hb i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨_, rfl⟩
  · fin_cases i
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem swap_tuple_fourth_entry_valuation {F : Type} [Field F] (w : Valuation F Γ)
    (u : Fin 4 → F) : ∃ b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)], w (b 3) = norm_sup w b := by
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun i => w (u i)
  have ratio_bilinear_derivation_difference : w (sorted_index_map w u 3) = max (w (u 2)) (w (u 3)) := by
    unfold sorted_index_map
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h2.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h2)]
  have e1 : w (sorted_index_map w u 1) = max (w (u 0)) (w (u 1)) := by
    unfold sorted_index_map
    split_ifs with h1 h2 h2
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_left h1.le]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
    · simp [Equiv.swap_apply_of_ne_of_ne, max_eq_right (not_lt.1 h1)]
  have full : ∀ b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)], w (u i0) ≤ w (b 3) → w (b 3) = norm_sup w b := by
    intro b hb hle
    refine le_antisymm (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3)) ?_
    refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ := swap_tuple_entries_from_original w u b hb i
    rw [hj]
    refine le_trans ?_ hle
    rw [← kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ j)
  fin_cases i0
  · exact ⟨swap_last_two (sorted_index_map w u), by simp, full _ (by simp) (by
      show w (u 0) ≤ w (sorted_index_map w u 1)
      rw [e1]; exact le_max_left _ _)⟩
  · exact ⟨swap_last_two (sorted_index_map w u), by simp, full _ (by simp) (by
      show w (u 1) ≤ w (sorted_index_map w u 1)
      rw [e1]; exact le_max_right _ _)⟩
  · exact ⟨sorted_index_map w u, by simp, full (sorted_index_map w u) (by simp) (by
      show w (u 2) ≤ w (sorted_index_map w u 3)
      rw [ratio_bilinear_derivation_difference]; exact le_max_left _ _)⟩
  · exact ⟨sorted_index_map w u, by simp, full (sorted_index_map w u) (by simp) (by
      show w (u 3) ≤ w (sorted_index_map w u 3)
      rw [ratio_bilinear_derivation_difference]; exact le_max_right _ _)⟩

theorem swap_tuple_valuation_case_split : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, min_pair_ratio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → valuation_int_part L = 0 → Θ ≠ 0 → valuation_int_part Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).base_valuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      ∀ b ∈ [sorted_index_map (C.S y).base_valuation u, swap_last_two (sorted_index_map (C.S y).base_valuation u)], (C.S y).base_valuation (b 3) = norm_sup (C.S y).base_valuation b →
        if (C.S y).base_valuation (b 0 + b 1) < (C.S y).base_valuation (b 1) then
          (C.S y).base_valuation (b 1 * sum_ratio_term D (C.S y).δ0 b / lam D b) ^ 2 = Θ * (C.S y).base_valuation (b 1 / b 3)
        else (C.S y).base_valuation (b 1 / b 3) = Θ := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1 b hb h3
  have hE := main_result_generalized hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1
  have hF := unified_valuation_bounds hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1
  have field_descent_to_valuation := main_valuation_bound_unified hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1
  obtain ⟨⟨q0, zero_character_bounded_denominator⟩, hB0⟩ := derivation_valuation_power_bound_valuation_injectivity_and_permutation_symmetry hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y
  have hC := (bound_under_permutation hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y d).1
  have hA := derivation_valuation_nonzero_bound hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y d
  have exists_lift_with_decomposition := valuation_of_two_agrees (C.S y) d
  obtain ⟨h_theta_3, h_weight_decrease, hHs, h_analytic_on_nhd⟩ := h1
  have h_has_fderiv_2 : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S y).w d) ((C.S y).δ d) u = Θ ^ 28 * L ^ 98 := by
    have admissible_norm_eq := strict_inequality_transfer_between_valuations (C.S y) d u (sub_equiv_inductive_4.ne 0) hE.2
    have h_main_apply_2 := main_implication_valuation_injectivity_and_permutation_symmetry hG K F D u sub_equiv_inductive_4 ((C.S y).w d) ((C.S y).δ d) (C.q y d) Θ
      (exists_lift_with_decomposition ▸ (C.S y).small) ((C.S y).ap d) (C.frob y d) hC admissible_norm_eq h_weight_decrease (h_theta_3 ▸ hL) hΘ (exists_lift_with_decomposition ▸ h2)
      (by
        intro b' hb' h_g3_fixed
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        rcases hb' with rfl | rfl
        · exact ⟨(hHs h_g3_fixed).1, (hHs h_g3_fixed).2.1, (hHs h_g3_fixed).2.2.1⟩
        · exact ⟨(h_analytic_on_nhd h_g3_fixed).1, (h_analytic_on_nhd h_g3_fixed).2.1, (h_analytic_on_nhd h_g3_fixed).2.2.1⟩)
    obtain ⟨b', hb', h_g3_fixed⟩ := swap_tuple_fourth_entry_valuation ((C.S y).w d) u
    have hH : single_map_equivalence_data D ((C.S y).w d) ((C.S y).δ d) b' Θ ∧ (C.S y).w d (lam D b') = L := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      rcases hb' with rfl | rfl
      · exact ⟨hHs, h_theta_3⟩
      · exact ⟨h_analytic_on_nhd, (valuation_invariant_under_lam D _ _).trans h_theta_3⟩
    have hr := h_main_apply_2 b' hb' h_g3_fixed
    have h5 := (hH.1 h_g3_fixed).2.2.2.2
    have hX : (C.S y).w d (b' 1 / b' 3) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) (hH.1 h_g3_fixed).1)
    by_cases hc : (C.S y).w d (b' 0 + b' 1) < (C.S y).w d (b' 1)
    · rw [if_pos hc] at hr h5
      rw [hH.2, show ∀ z : Γ, z ^ 56 = (z ^ 2) ^ 28 from fun z => by rw [← pow_mul], h5,
        mul_pow] at hr
      apply mul_right_cancel₀ (pow_ne_zero 28 hX)
      rw [hr]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [if_neg hc] at hr h5
      rw [hr, h5, hH.2]
  have valuation_inj_symmetry := main_implication_valuation_injectivity_and_permutation_symmetry hG K F D u sub_equiv_inductive_4 (C.S y).base_valuation (C.S y).δ0 q0 Θ (C.S y).small
    (C.S y).alpha_idempotent_on_projection zero_character_bounded_denominator (hB0 q0 zero_character_bounded_denominator).1 hE.2 hE.1 (hF.1 ▸ hL) hΘ h2
    (fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, field_descent_to_valuation b hb h3⟩)
  have is_homogeneous : (C.S y).base_valuation (lam D b) = L := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hF.1
    · exact (valuation_invariant_under_lam D _ _).trans hF.1
  have hr := valuation_inj_symmetry b hb h3
  rw [← hA.1, h_has_fderiv_2, is_homogeneous] at hr
  have h_l_pow_ne_zero : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
  have h_is_integral_8 : (28 : ℕ) ≠ 0 := by norm_num
  by_cases hc : (C.S y).base_valuation (b 0 + b 1) < (C.S y).base_valuation (b 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' h_is_integral_8).1 ?_
    apply mul_right_cancel₀ h_l_pow_ne_zero
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' h_is_integral_8).1 ?_
    apply mul_right_cancel₀ h_l_pow_ne_zero
    rw [← hr]

end one_d_propagation

theorem one_d_propagation : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, min_pair_ratio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → valuation_int_part L = 0 → Θ ≠ 0 → valuation_int_part Θ = 0 →
    ∀ y d, Θ ≤ (C.S y).base_valuation 2 → One D ((C.S y).w d) ((C.S y).δ d) u L Θ →
      One D (C.S y).base_valuation (C.S y).δ0 u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1
  have hE := one_d_propagation.main_result_generalized hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1
  have hF := one_d_propagation.unified_valuation_bounds hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1
  have field_descent_to_valuation := one_d_propagation.main_valuation_bound_unified hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1
  have hH := one_d_propagation.valuation_bound_propagation_valuation_injectivity_and_permutation_symmetry hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1
  have hI := one_d_propagation.swap_tuple_valuation_case_split hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d h2 h1
  have cubic_diophantine_bound_for_helper_fn : ∀ b ∈ [sorted_index_map (C.S y).base_valuation u, swap_last_two (sorted_index_map (C.S y).base_valuation u)], single_map_equivalence_data D (C.S y).base_valuation (C.S y).δ0 b Θ :=
    fun b hb h3 => ⟨(hF.2 b hb h3).1, (hF.2 b hb h3).2, field_descent_to_valuation b hb h3, hH b hb h3, hI b hb h3⟩
  exact ⟨hF.1, hE.1, cubic_diophantine_bound_for_helper_fn _ (by simp), cubic_diophantine_bound_for_helper_fn _ (by simp)⟩
theorem valuation_determines_element_valuation_map_and_derivation_transfer {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (hl : log_cubed_bound a = log_cubed_bound b)
    (ho : valuation_int_part a = valuation_int_part b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

def valuation_pair_shift_condition {F : Type} [Field F] (w w' : Valuation F Γ) (T : Set F) (len : ℝ) : Prop :=
  ∀ g ∈ T, valuation_int_part (w' g) = -valuation_int_part (w g) ∧ log_cubed_bound (w' g) = log_cubed_bound (w g) - len * valuation_int_part (w g) ∧ (w g ≤ 1 ↔ w' g ≤ 1)

theorem valuation_pair_agrees_on_zero {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (h : valuation_pair_shift_condition w w' T len) {g : F} (hg : g ∈ T) (ho : valuation_int_part (w g) = 0) :
    w' g = w g := by
  by_cases permuted_u_nonzero : g = 0
  · simp [permuted_u_nonzero]
  obtain ⟨h1, h2, -⟩ := h g hg
  exact valuation_determines_element_valuation_map_and_derivation_transfer (by simpa using permuted_u_nonzero) (by simpa using permuted_u_nonzero) (by rw [h2, ho]; simp)
    (by rw [h1, ho]; simp)

theorem valuation_pair_order_preservation {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (h : valuation_pair_shift_condition w w' T len) {a b : F} (hb : b ≠ 0) (hab : a / b ∈ T) :
    w a ≤ w b ↔ w' a ≤ w' b := by
  have := (h _ hab).2.2
  rw [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using hb)),
    div_le_one₀ (zero_lt_iff.mpr (by simpa using hb))] at this
  exact this

theorem valuation_pair_max_bound_transfer {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F} {len : ℝ}
    (hT : valuation_pair_shift_condition w w' T len) {A sl2_triple_module_conversion etale_lifting : F} (h1 : sl2_triple_module_conversion ≠ 0) (h2 : etale_lifting ≠ 0)
    (hm : A ≠ 0 → A / sl2_triple_module_conversion ∈ T ∧ A / etale_lifting ∈ T) (h : w A ≤ max (w sl2_triple_module_conversion) (w etale_lifting)) :
    w' A ≤ max (w' sl2_triple_module_conversion) (w' etale_lifting) := by
  by_cases hA : A = 0
  · simp [hA]
  obtain ⟨m1, max_val_second_pair⟩ := hm hA
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left ((valuation_pair_order_preservation hT h1 m1).mp h)
  · exact le_max_of_le_right ((valuation_pair_order_preservation hT h2 max_val_second_pair).mp h)

theorem list_member_in_degree_one {F : Type} [Field F] (L : List F) {x : F} (hx : x ∈ L) :
    x = 0 ∨ x ∈ bounded_integer_span_derivation_valuation_complex 1 L := by
  right
  obtain ⟨i, rfl⟩ := List.get_of_mem hx
  refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
  · show |(if j = i then (1 : ℤ) else 0)| ≤ 1
    split_ifs <;> simp
  · rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp

theorem degree_monotone_valuation_map_and_derivation_transfer {F : Type} [Field F] {L : List F} {N M : ℕ} (h : N ≤ M) {a : F}
    (ha : a = 0 ∨ a ∈ bounded_integer_span_derivation_valuation_complex N L) : a = 0 ∨ a ∈ bounded_integer_span_derivation_valuation_complex M L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · exact Or.inl ha
  · exact Or.inr ⟨e, fun i => (he i).trans (by exact_mod_cast h), rfl⟩

theorem degree_product_bound_valuation_map_and_derivation_transfer {F : Type} [Field F] {L : List F} {N M : ℕ} {a b : F}
    (ha : a = 0 ∨ a ∈ bounded_integer_span_derivation_valuation_complex N L) (hb : b = 0 ∨ b ∈ bounded_integer_span_derivation_valuation_complex M L) :
    a * b = 0 ∨ a * b ∈ bounded_integer_span_derivation_valuation_complex (N + M) L := by
  by_cases a0 : a = 0
  · simp [a0]
  by_cases index_three : b = 0
  · simp [index_three]
  right
  obtain ⟨e, he, rfl⟩ := ha.resolve_left a0
  obtain ⟨f, hf, rfl⟩ := hb.resolve_left index_three
  refine ⟨e + f, fun i => ?_, ?_⟩
  · push_cast; exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hz : L.get i = 0
  · have e0 : e i = 0 := by
      by_contra hc
      exact a0 (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    have pair_zero_eq_encode_decode_state : f i = 0 := by
      by_contra hc
      exact index_three (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, zero_zpow _ hc]))
    simp [e0, pair_zero_eq_encode_decode_state]
  · rw [Pi.add_apply, zpow_add₀ hz]

theorem degree_inverse_bound {F : Type} [Field F] {L : List F} {N : ℕ} {a : F}
    (ha : a = 0 ∨ a ∈ bounded_integer_span_derivation_valuation_complex N L) : a⁻¹ = 0 ∨ a⁻¹ ∈ bounded_integer_span_derivation_valuation_complex N L := by
  rcases ha with ha | ⟨e, he, rfl⟩
  · simp [ha]
  · exact Or.inr ⟨-e, fun i => by simpa using he i, by simp [zpow_neg, Finset.prod_inv_distrib]⟩

theorem degree_quotient_bound {F : Type} [Field F] {L : List F} {N M : ℕ} {a b : F}
    (ha : a = 0 ∨ a ∈ bounded_integer_span_derivation_valuation_complex N L) (hb : b = 0 ∨ b ∈ bounded_integer_span_derivation_valuation_complex M L) :
    a / b = 0 ∨ a / b ∈ bounded_integer_span_derivation_valuation_complex (N + M) L := by
  rw [div_eq_mul_inv]; exact degree_product_bound_valuation_map_and_derivation_transfer ha (degree_inverse_bound hb)

theorem degree_power_bound {F : Type} [Field F] {L : List F} {N : ℕ} {a : F}
    (ha : a = 0 ∨ a ∈ bounded_integer_span_derivation_valuation_complex N L) (n : ℕ) : a ^ n = 0 ∨ a ^ n ∈ bounded_integer_span_derivation_valuation_complex (n * N) L := by
  induction n with
  | zero => exact Or.inr ⟨0, by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]; exact degree_product_bound_valuation_map_and_derivation_transfer ih ha

theorem membership_in_solution_set {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {δ q : F → F} {u : Fin 4 → F} {N : ℕ} {x : F}
    (hx : x = 0 ∨ x ∈ bounded_integer_span_derivation_valuation_complex N (bounded_height_framework.valuation_dichotomy_main.test_list D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => specific_polynomial_list D δ q (u ∘ σ)))
    (hN : N ≤ 400) (x0 : x ≠ 0) : x ∈ permuted_extended_span_set D δ q u :=
  ((degree_monotone_valuation_map_and_derivation_transfer hN hx).resolve_left x0)

theorem base_list_membership_in_power_set {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {δ q : F → F} {u : Fin 4 → F} {x : F} (hx : x ∈ bounded_height_framework.valuation_dichotomy_main.test_list D δ u) :
    x = 0 ∨ x ∈ bounded_integer_span_derivation_valuation_complex 1 (bounded_height_framework.valuation_dichotomy_main.test_list D δ u ++
      (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => specific_polynomial_list D δ q (u ∘ σ)) :=
  list_member_in_degree_one _ (List.mem_append_left _ hx)

theorem closure_under_operations_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i j k : Fin 4) :
    (2 : F) ∈ bounded_height_framework.valuation_dichotomy_main.test_list D δ u ∧ u i ∈ bounded_height_framework.valuation_dichotomy_main.test_list D δ u ∧ u i + u j ∈ bounded_height_framework.valuation_dichotomy_main.test_list D δ u ∧
    derivative_ratio_valuation_dichotomy_main D (u i / u j) ∈ bounded_height_framework.valuation_dichotomy_main.test_list D δ u ∧ delta_symbol_half D δ (u i / u k) (u j / u k) ∈ bounded_height_framework.valuation_dichotomy_main.test_list D δ u ∧
    sum_ratio_term D δ u ∈ bounded_height_framework.valuation_dichotomy_main.test_list D δ u := by
  have hA : ∀ x, x ∈ (List.finRange 4).flatMap (fun i => List.ofFn (fun j => u i + u j) ++
      List.ofFn (fun j => derivative_ratio_valuation_dichotomy_main D (u i / u j)) ++ (List.finRange 4).flatMap fun j =>
        List.ofFn fun k => delta_symbol_half D δ (u i / u k) (u j / u k)) → x ∈ bounded_height_framework.valuation_dichotomy_main.test_list D δ u := fun x hx =>
    List.mem_append_left _ (List.mem_append_right _ hx)
  refine ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)),
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_ofFn.mpr ⟨i, rfl⟩))), hA _ ?_, hA _ ?_, hA _ ?_, ?_⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_left _
      (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩
  · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_append_right _
      (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_ofFn.mpr ⟨k, rfl⟩⟩)⟩
  · refine List.mem_append_right _ (List.mem_ofFn.mpr ⟨0, ?_⟩)
    simp [good_tuple_drop]

def combined_list {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) : List F :=
  bounded_height_framework.valuation_dichotomy_main.test_list D δ u ++
    (Finset.univ : Finset (Equiv.Perm (Fin 4))).toList.flatMap fun σ => specific_polynomial_list D δ q (u ∘ σ)

theorem product_identity_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g k : F} (permuted_u_nonzero : g ≠ 0) (drop_first_var_aeval : k ≠ 0) :
    delta_symbol_half D δ (g * k) k - delta_symbol_half D δ g k = (δ (g * k) - g * δ k - k * δ g) * D k / (g * k * k) / 2 := by
  simp only [delta_symbol_half, symbol, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem valuation_bound_on_expression {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (norm_bound_via_real_span : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) :
    w (delta_ratio_over_lam D δ b - delta_symbol_half D δ (b 0 / b 3) (b 1 / b 3) / lam D b) ≤ 1 := by
  set g := b 0 / b 1
  set k := b 1 / b 3
  have permuted_u_nonzero : g ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have drop_first_var_aeval : k ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have hgk : b 0 / b 3 = g * k := by
    have := hb 1; have := hb 3; simp only [g, k]; field_simp
  have hl : lam D b = D k / k := rfl
  rw [delta_ratio_over_lam, hgk, ← sub_div, ← neg_sub, neg_div, Valuation.map_neg, product_identity_valuation_map_and_derivation_transfer D δ permuted_u_nonzero drop_first_var_aeval, hl]
  by_cases hD : D k = 0
  · simp [hD]
  have e : (δ (g * k) - g * δ k - k * δ g) * D k / (g * k * k) / 2 / (D k / k) =
      (δ (g * k) - g * δ k - k * δ g) / (2 * (g * k)) := by field_simp
  rw [e, map_div₀, map_mul, map_mul]
  have between_points_inequality : w 2 ≠ 0 := by simpa using h2
  have valuation_bound_sum_T7 : w g ≠ 0 := by simpa using permuted_u_nonzero
  have torsion_implies_linear_action : w k ≠ 0 := by simpa using drop_first_var_aeval
  rw [div_le_one₀ (zero_lt_iff.mpr (mul_ne_zero between_points_inequality (mul_ne_zero valuation_bound_sum_T7 torsion_implies_linear_action)))]
  exact norm_bound_via_real_span.mul g k

theorem valuation_power_substitution {F : Type} [Field F] {w : Valuation F Γ} {x y r : F} {c : Γ}
    (hxy : w (x - y) ≤ 1) (h : w (r ^ 2 * x ^ 14) ≤ max c (w r ^ 2)) :
    w (r ^ 2 * y ^ 14) ≤ max c (w r ^ 2) := by
  by_cases hy : w y ≤ 1
  · simp only [map_mul, map_pow]
    exact le_max_of_le_right (mul_le_of_le_one_right' (pow_le_one' hy 14))
  · rw [not_le] at hy
    have e : w x = w y := by
      have := w.map_add_eq_of_lt_left (x := y) (y := x - y) (lt_of_le_of_lt hxy hy)
      rwa [add_sub_cancel] at this
    simp only [map_mul, map_pow] at h ⊢
    rwa [e] at h

theorem valuation_max_characterization {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) (k : Fin 4) :
    v (b k) = norm_sup v b ↔ ∀ i, v (b i) ≤ v (b k) := by
  constructor
  · intro h i; rw [h]; exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ i)
  · intro h
    exact le_antisymm (Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ k))
      (Finset.sup_le fun i _ => h i)

theorem valuation_invariant_under_transfer {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : valuation_pair_shift_condition w w' (permuted_extended_span_set D δ q u) len) (hu : ∀ i, u i ≠ 0) :
    sorted_index_map w' u = sorted_index_map w u := by
  have key : ∀ i j, (w (u i) < w (u j) ↔ w' (u i) < w' (u j)) := fun i j => by
    rw [← not_le, ← not_le, valuation_pair_order_preservation hT (hu i) (membership_in_solution_set
      (degree_quotient_bound (base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D δ u j 0 0).2.1)
        (base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D δ u i 0 0).2.1)) (by norm_num)
      (div_ne_zero (hu j) (hu i)))]
  simp only [sorted_index_map, key]

theorem valuation_transfer_with_permutation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ} (π : Perm (Fin 4))
    (hT : valuation_pair_shift_condition w w' (permuted_extended_span_set D δ q u) len) (sub_equiv_inductive_4 : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (h_pow_le_pow_6 : (2 : F) ≠ 0)
    (norm_bound_via_real_span : approximation_sequence 2 w δ) (dense_range_linear_functional_approximation : approximation_sequence 2 w' δ) (h_int_part_zero : valuation_int_part Θ = 0)
    (hX : w (u (π 3)) = norm_sup w (u ∘ π) → single_map_equivalence_data D w δ (u ∘ π) Θ → ∃ X : F,
      (X = 0 ∨ X ∈ bounded_integer_span_derivation_valuation_complex 8 (combined_list D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0) + u (π 1)) < w' (u (π 1)) then
        w' (u (π 1) * sum_ratio_term D δ (u ∘ π) / lam D (u ∘ π)) ^ 2 = Θ * w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ))
    (h : single_map_equivalence_data D w δ (u ∘ π) Θ) : single_map_equivalence_data D w' δ (u ∘ π) Θ := by
  have hb : ∀ i, u (π i) ≠ 0 := fun i => sub_equiv_inductive_4.ne _
  have construct_step_element : ∀ i, u (π i) = 0 ∨ u (π i) ∈ bounded_integer_span_derivation_valuation_complex 1 (combined_list D δ q u) := fun i =>
    base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D δ u (π i) 0 0).2.1
  have quadratic_form_lattice_bounds : (2 : F) = 0 ∨ (2 : F) ∈ bounded_integer_span_derivation_valuation_complex 1 (combined_list D δ q u) :=
    base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D δ u 0 0 0).1
  have definable_by_bounded_degree_polynomials : u (π 0) + u (π 1) = 0 ∨ u (π 0) + u (π 1) ∈ bounded_integer_span_derivation_valuation_complex 1 (combined_list D δ q u) :=
    base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D δ u (π 0) (π 1) 0).2.2.1
  have coord_proj_log_growth_2 : ∀ i j, derivative_ratio_valuation_dichotomy_main D (u (π i) / u (π j)) = 0 ∨
      derivative_ratio_valuation_dichotomy_main D (u (π i) / u (π j)) ∈ bounded_integer_span_derivation_valuation_complex 1 (combined_list D δ q u) := fun i j =>
    base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D δ u (π i) (π j) 0).2.2.2.1
  have h_pair_element_zero : delta_symbol_half D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) = 0 ∨
      delta_symbol_half D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) ∈ bounded_integer_span_derivation_valuation_complex 1 (combined_list D δ q u) :=
    base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D δ u (π 0) (π 1) (π 3)).2.2.2.2.1
  simp only [single_map_equivalence_data, Function.comp_apply] at h ⊢
  intro hP'
  have hP : w (u (π 3)) = norm_sup w (u ∘ π) := by
    have e := (valuation_max_characterization w' (u ∘ π) 3).mp hP'
    refine (valuation_max_characterization w (u ∘ π) 3).mpr fun i => ?_
    exact (valuation_pair_order_preservation hT (hb 3) (membership_in_solution_set (degree_quotient_bound (construct_step_element i) (construct_step_element 3))
      (by norm_num) (div_ne_zero (hb i) (hb 3)))).mpr (e i)
  obtain ⟨X, hXm, lam_sq_over_56, h_span_bound, h_iterated_bound_3⟩ := hX hP (by simpa only [single_map_equivalence_data, Function.comp_apply] using h)
  obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector, -⟩ := h hP
  have assignment_family : X ∈ permuted_extended_span_set D δ q u := membership_in_solution_set hXm (by norm_num) lam_sq_over_56
  have pow_sum_bound : w' X = Θ := (valuation_pair_agrees_on_zero hT assignment_family (h_span_bound ▸ h_int_part_zero)).trans h_span_bound
  have matrix_offdiag_left : u (π 1) / u (π 3) ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have height_spectrum_bounds := degree_quotient_bound (construct_step_element 1) (construct_step_element 3)
  refine ⟨?_, ?_, ?_, ?_, h_iterated_bound_3 pow_sum_bound⟩
  · rw [← pow_sum_bound]
    refine (valuation_pair_order_preservation hT matrix_offdiag_left (membership_in_solution_set (degree_quotient_bound hXm height_spectrum_bounds) (by norm_num)
      (div_ne_zero lam_sq_over_56 matrix_offdiag_left))).mp ?_
    rw [h_span_bound]; exact c1
  · have sl2_triple_module_conversion : (2 : F) ^ 7 * X ^ 4 ≠ 0 := mul_ne_zero (pow_ne_zero _ h_pow_le_pow_6) (pow_ne_zero _ lam_sq_over_56)
    have etale_lifting : X ^ 7 ≠ 0 := pow_ne_zero _ lam_sq_over_56
    have integer_monoid_algebra := degree_power_bound (degree_quotient_bound definable_by_bounded_degree_polynomials (construct_step_element 3)) 7
    have := valuation_pair_max_bound_transfer hT (A := ((u (π 0) + u (π 1)) / u (π 3)) ^ 7) sl2_triple_module_conversion etale_lifting
      (fun hA => ⟨membership_in_solution_set (degree_quotient_bound integer_monoid_algebra (degree_product_bound_valuation_map_and_derivation_transfer
        (degree_power_bound quadratic_form_lattice_bounds 7) (degree_power_bound hXm 4))) (by norm_num) (div_ne_zero hA sl2_triple_module_conversion),
        membership_in_solution_set (degree_quotient_bound integer_monoid_algebra (degree_power_bound hXm 7)) (by norm_num)
          (div_ne_zero hA etale_lifting)⟩)
      (by simpa only [map_pow, map_mul, h_span_bound] using c2)
    simpa only [map_pow, map_mul, pow_sum_bound] using this
  · have sl2_triple_module_conversion : (2 : F) ^ 7 * X ^ 4 / (u (π 1) / u (π 3)) ^ 3 ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ h_pow_le_pow_6) (pow_ne_zero _ lam_sq_over_56)) (pow_ne_zero _ matrix_offdiag_left)
    have etale_lifting : X ^ 7 ≠ 0 := pow_ne_zero _ lam_sq_over_56
    have exp_map_zero_or_in_anti_diag : ratio_over_lam D (u ∘ π) = 0 ∨ ratio_over_lam D (u ∘ π) ∈ bounded_integer_span_derivation_valuation_complex 2 (combined_list D δ q u) :=
      degree_quotient_bound (coord_proj_log_growth_2 0 1) (coord_proj_log_growth_2 1 3)
    have integer_monoid_algebra := degree_product_bound_valuation_map_and_derivation_transfer (degree_quotient_bound (construct_step_element 0) (construct_step_element 1)) (degree_power_bound exp_map_zero_or_in_anti_diag 7)
    have := valuation_pair_max_bound_transfer hT (A := u (π 0) / u (π 1) * ratio_over_lam D (u ∘ π) ^ 7) sl2_triple_module_conversion etale_lifting
      (fun hA => ⟨membership_in_solution_set (degree_quotient_bound integer_monoid_algebra (degree_quotient_bound (degree_product_bound_valuation_map_and_derivation_transfer
        (degree_power_bound quadratic_form_lattice_bounds 7) (degree_power_bound hXm 4)) (degree_power_bound height_spectrum_bounds 3)))
          (by norm_num) (div_ne_zero hA sl2_triple_module_conversion),
        membership_in_solution_set (degree_quotient_bound integer_monoid_algebra (degree_power_bound hXm 7)) (by norm_num)
          (div_ne_zero hA etale_lifting)⟩)
      (by simpa only [map_pow, map_mul, map_div₀, h_span_bound] using matrix_divisibility_implies_subspace_preservation)
    simpa only [map_pow, map_mul, map_div₀, pow_sum_bound] using this
  · have e1 := valuation_bound_on_expression D norm_bound_via_real_span h_pow_le_pow_6 (u ∘ π) hb
    have h_finrank_sum_eq := valuation_bound_on_expression D dense_range_linear_functional_approximation h_pow_le_pow_6 (u ∘ π) hb
    simp only [Function.comp_apply] at e1 h_finrank_sum_eq
    set M := delta_symbol_half D δ (u (π 0) / u (π 3)) (u (π 1) / u (π 3)) / lam D (u ∘ π)
    have matrix_Z_def : M = 0 ∨ M ∈ bounded_integer_span_derivation_valuation_complex 2 (combined_list D δ q u) := degree_quotient_bound h_pair_element_zero (coord_proj_log_growth_2 1 3)
    have val_power_subst := valuation_power_substitution e1 four_element_fin_vector
    have sl2_triple_module_conversion : (2 : F) ^ 7 ≠ 0 := pow_ne_zero _ h_pow_le_pow_6
    have etale_lifting : (u (π 0) / u (π 1)) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero (hb 0) (hb 1))
    have degree_power_bound_2 := degree_power_bound (degree_quotient_bound (construct_step_element 0) (construct_step_element 1)) 2
    have integer_monoid_algebra := degree_product_bound_valuation_map_and_derivation_transfer degree_power_bound_2 (degree_power_bound matrix_Z_def 14)
    have := valuation_pair_max_bound_transfer hT (A := (u (π 0) / u (π 1)) ^ 2 * M ^ 14) sl2_triple_module_conversion etale_lifting
      (fun hA => ⟨membership_in_solution_set (degree_quotient_bound integer_monoid_algebra (degree_power_bound quadratic_form_lattice_bounds 7)) (by norm_num)
          (div_ne_zero hA sl2_triple_module_conversion),
        membership_in_solution_set (degree_quotient_bound integer_monoid_algebra degree_power_bound_2) (by norm_num) (div_ne_zero hA etale_lifting)⟩)
      (by simpa only [map_pow] using val_power_subst)
    refine valuation_power_substitution (x := M) ?_ (by simpa only [map_pow] using this)
    rw [Valuation.map_sub_swap]; exact h_finrank_sum_eq

theorem valuation_sum_dominance_valuation_map_and_derivation_transfer {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w b) : w a = w b := by
  by_contra kernel_nonzero_3
  rw [w.map_add_of_distinct_val kernel_nonzero_3] at h
  exact absurd h (not_lt.mpr (le_max_right _ _))

theorem valuation_determined_by_first_two {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (sub_equiv_inductive_4 : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ)
    (hc : w (sorted_index_map w u 0 + sorted_index_map w u 1) < w (sorted_index_map w u 1)) (hP : ∀ i, w (sorted_index_map w u i) ≤ w (sorted_index_map w u 3)) :
    sorted_index_map w u = u := by
  have h_log_sum_two_three : u 2 + u 3 = -(u 0 + u 1) := by
    have := sub_equiv_inductive_4.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases height_zero_one_bound : w (u 1) < w (u 0)
  · have hc' : w (u 1 + u 0) < w (u 0) := by
      by_cases h23 : w (u 3) < w (u 2) <;> simpa [sorted_index_map, height_zero_one_bound, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (valuation_sum_dominance_valuation_map_and_derivation_transfer w hc') (ne_of_lt height_zero_one_bound)
  by_cases h23 : w (u 3) < w (u 2)
  · have hc' : w (u 0 + u 1) < w (u 1) := by simpa [sorted_index_map, height_zero_one_bound, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 1) ≤ w (u 2) := by simpa [sorted_index_map, height_zero_one_bound, h23, swap_apply_of_ne_of_ne] using hP 1
    have e : w (u 2 + u 3) = w (u 2) := w.map_add_eq_of_lt_left h23
    rw [h_log_sum_two_three, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [sorted_index_map, height_zero_one_bound, h23]

theorem valuation_determined_by_last_two {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (sub_equiv_inductive_4 : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ)
    (hc : w (sorted_index_map w u 2 + sorted_index_map w u 3) < w (sorted_index_map w u 3)) (hP : ∀ i, w (sorted_index_map w u i) ≤ w (sorted_index_map w u 1)) :
    sorted_index_map w u = u := by
  have h_log_sum_two_three : u 2 + u 3 = -(u 0 + u 1) := by
    have := sub_equiv_inductive_4.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  by_cases h23 : w (u 3) < w (u 2)
  · have hc' : w (u 3 + u 2) < w (u 2) := by
      by_cases height_zero_one_bound : w (u 1) < w (u 0) <;> simpa [sorted_index_map, height_zero_one_bound, h23, swap_apply_of_ne_of_ne] using hc
    exact absurd (valuation_sum_dominance_valuation_map_and_derivation_transfer w hc') (ne_of_lt h23)
  by_cases height_zero_one_bound : w (u 1) < w (u 0)
  · have hc' : w (u 2 + u 3) < w (u 3) := by simpa [sorted_index_map, height_zero_one_bound, h23, swap_apply_of_ne_of_ne] using hc
    have hP' : w (u 3) ≤ w (u 0) := by simpa [sorted_index_map, height_zero_one_bound, h23, swap_apply_of_ne_of_ne] using hP 3
    have e : w (u 0 + u 1) = w (u 0) := w.map_add_eq_of_lt_left height_zero_one_bound
    rw [← neg_neg (u 0 + u 1), ← h_log_sum_two_three, Valuation.map_neg] at e
    exact absurd (e ▸ hc') (not_lt.mpr hP')
  · simp [sorted_index_map, height_zero_one_bound, h23]

theorem witness_existence_non_cancellation_case {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ} (π : Perm (Fin 4))
    (hT : valuation_pair_shift_condition w w' (permuted_extended_span_set D δ q u) len) (sub_equiv_inductive_4 : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (hn : ¬ w (u (π 0) + u (π 1)) < w (u (π 1))) (h5 : w (u (π 1) / u (π 3)) = Θ) :
    ∃ X : F, (X = 0 ∨ X ∈ bounded_integer_span_derivation_valuation_complex 8 (combined_list D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u (π 0) + u (π 1)) < w' (u (π 1)) then
        w' (u (π 1) * sum_ratio_term D δ (u ∘ π) / lam D (u ∘ π)) ^ 2 = Θ * w' (u (π 1) / u (π 3))
      else w' (u (π 1) / u (π 3)) = Θ) := by
  have hb : ∀ i, u (π i) ≠ 0 := fun i => sub_equiv_inductive_4.ne _
  have construct_step_element : ∀ i, u (π i) = 0 ∨ u (π i) ∈ bounded_integer_span_derivation_valuation_complex 1 (combined_list D δ q u) := fun i =>
    base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D δ u (π i) 0 0).2.1
  have definable_by_bounded_degree_polynomials : u (π 0) + u (π 1) = 0 ∨ u (π 0) + u (π 1) ∈ bounded_integer_span_derivation_valuation_complex 1 (combined_list D δ q u) :=
    base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D δ u (π 0) (π 1) 0).2.2.1
  refine ⟨u (π 1) / u (π 3), degree_monotone_valuation_map_and_derivation_transfer (by norm_num) (degree_quotient_bound (construct_step_element 1) (construct_step_element 3)),
    div_ne_zero (hb 1) (hb 3), h5, fun h' => ?_⟩
  have s0 : u (π 0) + u (π 1) ≠ 0 := sub_equiv_inductive_4.off _ _ (π.injective.ne (by decide))
  have hn' : ¬ w' (u (π 0) + u (π 1)) < w' (u (π 1)) := by
    rw [not_lt] at hn ⊢
    exact (valuation_pair_order_preservation hT s0 (membership_in_solution_set (degree_quotient_bound (construct_step_element 1) definable_by_bounded_degree_polynomials) (by norm_num)
      (div_ne_zero (hb 1) s0))).mp hn
  rw [if_neg hn']; exact h'

theorem witness_existence_cancellation_case {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {Θ : Γ}
    (hT : valuation_pair_shift_condition w w' (permuted_extended_span_set D δ q u) len) (sub_equiv_inductive_4 : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (hΘ : Θ ≠ 0)
    (hc : w (u 0 + u 1) < w (u 1)) (h5 : w (u 1 * sum_ratio_term D δ u / lam D u) ^ 2 = Θ * w (u 1 / u 3)) :
    ∃ X : F, (X = 0 ∨ X ∈ bounded_integer_span_derivation_valuation_complex 8 (combined_list D δ q u)) ∧ X ≠ 0 ∧ w X = Θ ∧ (w' X = Θ →
      if w' (u 0 + u 1) < w' (u 1) then
        w' (u 1 * sum_ratio_term D δ u / lam D u) ^ 2 = Θ * w' (u 1 / u 3)
      else w' (u 1 / u 3) = Θ) := by
  have hb : ∀ i, u i ≠ 0 := sub_equiv_inductive_4.ne
  have construct_step_element : ∀ i, u i = 0 ∨ u i ∈ bounded_integer_span_derivation_valuation_complex 1 (combined_list D δ q u) := fun i =>
    base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D δ u i 0 0).2.1
  have definable_by_bounded_degree_polynomials : u 0 + u 1 = 0 ∨ u 0 + u 1 ∈ bounded_integer_span_derivation_valuation_complex 1 (combined_list D δ q u) :=
    base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D δ u 0 1 0).2.2.1
  have h_sum_ratio_mem : sum_ratio_term D δ u = 0 ∨ sum_ratio_term D δ u ∈ bounded_integer_span_derivation_valuation_complex 1 (combined_list D δ q u) :=
    base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D δ u 0 0 0).2.2.2.2.2
  have p_adic_polynomial_bound_closure : lam D u = 0 ∨ lam D u ∈ bounded_integer_span_derivation_valuation_complex 1 (combined_list D δ q u) :=
    base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D δ u 1 3 0).2.2.2.1
  have matrix_offdiag_left : w (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have div_ne_zero_2 : w' (u 1 / u 3) ≠ 0 := by simpa using div_ne_zero (hb 1) (hb 3)
  have as_ideal_in_x : w ((u 1 * sum_ratio_term D δ u / lam D u) ^ 2 / (u 1 / u 3)) = Θ := by
    rw [map_div₀, map_pow, h5, mul_div_assoc, div_self matrix_offdiag_left, mul_one]
  refine ⟨(u 1 * sum_ratio_term D δ u / lam D u) ^ 2 / (u 1 / u 3), degree_quotient_bound (degree_power_bound
    (degree_quotient_bound (degree_product_bound_valuation_map_and_derivation_transfer (construct_step_element 1) h_sum_ratio_mem) p_adic_polynomial_bound_closure) 2) (degree_quotient_bound (construct_step_element 1) (construct_step_element 3)),
    fun h0 => hΘ (by rw [← as_ideal_in_x, h0, map_zero]), as_ideal_in_x, fun h' => ?_⟩
  have s0 : u 0 + u 1 ≠ 0 := sub_equiv_inductive_4.off 0 1 (by decide)
  have hc' : w' (u 0 + u 1) < w' (u 1) := by
    rw [← not_le] at hc ⊢
    rwa [← valuation_pair_order_preservation hT s0 (membership_in_solution_set (degree_quotient_bound (construct_step_element 1) definable_by_bounded_degree_polynomials) (by norm_num)
      (div_ne_zero (hb 1) s0))]
  rw [if_pos hc']
  rw [map_div₀, map_pow] at h'
  rw [← h', div_mul_cancel₀ _ div_ne_zero_2]

theorem one_case_valuation_transfer {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F} {L Θ : Γ}
    (hT : valuation_pair_shift_condition w w' (permuted_extended_span_set D δ q u) len) (sub_equiv_inductive_4 : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (h_pow_le_pow_6 : (2 : F) ≠ 0)
    (norm_bound_via_real_span : approximation_sequence 2 w δ) (dense_range_linear_functional_approximation : approximation_sequence 2 w' δ) (hL : L ≠ 0) (h_covering_condition : valuation_int_part L = 0) (hΘ : Θ ≠ 0)
    (h_int_part_zero : valuation_int_part Θ = 0)
    (hopen : sorted_index_map w u = u → w (u 1) = norm_sup w u → w (u 2 + u 3) < w (u 3) →
      single_map_equivalence_data D w' δ (swap_last_two u) Θ)
    (h : One D w δ u L Θ) : One D w' δ u L Θ := by
  have hu := sub_equiv_inductive_4.ne
  unfold bounded_height_framework.valuation_dichotomy_main.One at h ⊢
  obtain ⟨complexification_tensor_lift, hs, one_le_h, h_coeff_vanishes_4⟩ := h
  have sorted_index_id := valuation_invariant_under_transfer hT hu
  rw [sorted_index_id]
  set π : Perm (Fin 4) := (if w (u 1) < w (u 0) then swap 0 1 else 1) *
    (if w (u 3) < w (u 2) then swap 2 3 else 1) with pi_def_eq
  have hπ : sorted_index_map w u = u ∘ π := by simp only [sorted_index_map, pi_def_eq, Perm.coe_mul]
  have construct_step_element : ∀ i, u i = 0 ∨ u i ∈ bounded_integer_span_derivation_valuation_complex 1 (combined_list D δ q u) := fun i =>
    base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D δ u i 0 0).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hπ] at complexification_tensor_lift ⊢
    have relative_measure_of_cell_submodule : lam D (u ∘ π) ≠ 0 := fun h0 => hL (by rw [← complexification_tensor_lift, h0, map_zero])
    have h_in_span_set : lam D (u ∘ π) ∈ permuted_extended_span_set D δ q u := membership_in_solution_set (x := lam D (u ∘ π))
      (base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D δ u (π 1) (π 3) 0).2.2.2.1) (by norm_num) relative_measure_of_cell_submodule
    exact (valuation_pair_agrees_on_zero hT h_in_span_set (by rw [complexification_tensor_lift]; exact h_covering_condition)).trans complexification_tensor_lift
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hs' : w (u 0 + u 1) < w (u k) := by unfold norm_sup at hs; rwa [hk] at hs
    have s0 : u 0 + u 1 ≠ 0 := sub_equiv_inductive_4.off 0 1 (by decide)
    have definable_by_bounded_degree_polynomials : u 0 + u 1 = 0 ∨ u 0 + u 1 ∈ bounded_integer_span_derivation_valuation_complex 1 (combined_list D δ q u) :=
      base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D δ u 0 1 0).2.2.1
    have h' : w' (u 0 + u 1) < w' (u k) := by
      rw [← not_le] at hs' ⊢
      rwa [← valuation_pair_order_preservation hT s0 (membership_in_solution_set (degree_quotient_bound (construct_step_element k) definable_by_bounded_degree_polynomials)
        (by norm_num) (div_ne_zero (hu k) s0))]
    exact lt_of_lt_of_le h' (Finset.le_sup (f := fun i => w' (u i)) (Finset.mem_univ k))
  · rw [hπ] at one_le_h ⊢
    refine valuation_transfer_with_permutation π hT sub_equiv_inductive_4 h_pow_le_pow_6 norm_bound_via_real_span dense_range_linear_functional_approximation h_int_part_zero (fun hP hh => ?_) one_le_h
    obtain ⟨-, -, -, -, shifted_cl_index⟩ := hh hP
    simp only [Function.comp_apply] at shifted_cl_index
    by_cases h_nilpotent_3 : w (u (π 0) + u (π 1)) < w (u (π 1))
    · rw [if_pos h_nilpotent_3] at shifted_cl_index
      have e : sorted_index_map w u = u := valuation_determined_by_first_two sub_equiv_inductive_4 w (by rw [hπ]; exact h_nilpotent_3)
        (by rw [hπ]; exact (valuation_max_characterization w (u ∘ π) 3).mp hP)
      have hu' : u ∘ π = u := hπ.symm.trans e
      have block_index_injection : ∀ i, u (π i) = u i := fun i => congrFun hu' i
      simp only [block_index_injection, hu'] at h_nilpotent_3 shifted_cl_index ⊢
      exact witness_existence_cancellation_case hT sub_equiv_inductive_4 hΘ h_nilpotent_3 shifted_cl_index
    · rw [if_neg h_nilpotent_3] at shifted_cl_index
      exact witness_existence_non_cancellation_case π hT sub_equiv_inductive_4 h_nilpotent_3 shifted_cl_index
  · set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with h_c_def_4
    have hc0 : (π * c) 0 = π 2 := by simp [h_c_def_4, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc1 : (π * c) 1 = π 3 := by simp [h_c_def_4, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have norm_inv_two_complex_le_one : (π * c) 2 = π 0 := by simp [h_c_def_4, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc3 : (π * c) 3 = π 1 := by simp [h_c_def_4, Perm.mul_apply, swap_apply_of_ne_of_ne]
    have hc : swap_last_two (u ∘ π) = u ∘ ⇑(π * c) := by
      funext i; fin_cases i <;> simp [swap_last_two, h_c_def_4, swap_apply_of_ne_of_ne]
    by_cases hO : w (sorted_index_map w u 2 + sorted_index_map w u 3) < w (sorted_index_map w u 3) ∧
        ∀ i, w (sorted_index_map w u i) ≤ w (sorted_index_map w u 1)
    · have e := valuation_determined_by_last_two sub_equiv_inductive_4 w hO.1 hO.2
      rw [e] at hO ⊢
      exact hopen e ((valuation_max_characterization w u 1).mpr hO.2) hO.1
    · rw [hπ, hc] at h_coeff_vanishes_4 ⊢
      refine valuation_transfer_with_permutation (π * c) hT sub_equiv_inductive_4 h_pow_le_pow_6 norm_bound_via_real_span dense_range_linear_functional_approximation h_int_part_zero (fun hP hh => ?_) h_coeff_vanishes_4
      obtain ⟨-, -, -, -, shifted_cl_index⟩ := hh hP
      simp only [Function.comp_apply] at shifted_cl_index
      have hP' := (valuation_max_characterization w (u ∘ ⇑(π * c)) 3).mp hP
      simp only [Function.comp_apply, hc0, hc1, hc3] at hP' shifted_cl_index ⊢
      have h_nilpotent_3 : ¬ w (u (π 2) + u (π 3)) < w (u (π 3)) := by
        intro h_nilpotent_3
        apply hO
        rw [hπ]
        refine ⟨h_nilpotent_3, fun i => ?_⟩
        fin_cases i
        · exact hP' 2
        · exact hP' 3
        · exact hP' 0
        · exact hP' 1
      rw [if_neg h_nilpotent_3] at shifted_cl_index
      have := witness_existence_non_cancellation_case (Θ := Θ) (w' := w') (π * c) hT sub_equiv_inductive_4
        (by simpa only [hc0, hc1] using h_nilpotent_3) (by simpa only [hc1, hc3] using shifted_cl_index)
      simpa only [hc0, hc1, hc3] using this

namespace edge_propagation_one_symmetric

theorem strict_inequality_under_valuation_conditions {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (sub_equiv_inductive_4 : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ) (δ : F → F) (Θ : Γ) (h2 : w 2 < 1)
    (mf_height_exponent_bound : Θ ≤ w 2) (hl : w (lam D u) ≠ 0) (hP : w (u 1) = norm_sup w u)
    (hc : w (u 2 + u 3) < w (u 3)) (h : single_map_equivalence_data D w δ (swap_last_two u) Θ) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
  have hu : ∀ i, u i ≠ 0 := sub_equiv_inductive_4.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := sub_equiv_inductive_4.eq
    simpa [Fin.sum_univ_four] using this
  have hle : ∀ i, w (u i) ≤ w (u 1) := (valuation_max_characterization w u 1).mp hP
  have h23 : w (u 2) = w (u 3) := valuation_sum_dominance_valuation_map_and_derivation_transfer w hc
  have hs : u 0 + u 1 = -(u 2 + u 3) := by linear_combination hsum
  have height_zero_one_bound : w (u 0) = w (u 1) := by
    apply valuation_sum_dominance_valuation_map_and_derivation_transfer w
    rw [hs, Valuation.map_neg]
    exact lt_of_lt_of_le hc (hle 3)
  have hPa : w (swap_last_two u 3) = norm_sup w (swap_last_two u) := by
    refine (valuation_max_characterization w (swap_last_two u) 3).mpr fun i => ?_
    fin_cases i <;> simp [swap_last_two, hle]
  obtain ⟨c1, -, matrix_divisibility_implies_subspace_preservation, -, -⟩ := h hPa
  have h_card_bound_7 : Θ ≤ w (u 3 / u 1) := c1
  have avg_point_eq : w (u 2 / u 3 * (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) / derivative_ratio_valuation_dichotomy_main D (u 3 / u 1)) ^ 7) ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (u 3 / u 1) ^ 3) (Θ ^ 7) := matrix_divisibility_implies_subspace_preservation
  set matrix_product_identity_implication := derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) / derivative_ratio_valuation_dichotomy_main D (u 3 / u 1) with htc
  have is_homogeneous : lam D u ≠ 0 := fun h0 => hl (by rw [h0, map_zero])
  have h_deriv_ne_zero : D (u 1 / u 3) ≠ 0 := by
    intro h0; apply is_homogeneous; simp [lam, derivative_ratio_valuation_dichotomy_main, h0]
  have h_log_growth : derivative_ratio_valuation_dichotomy_main D (u 3 / u 1) = -lam D u := by
    have h1 := hu 1
    have h3 := hu 3
    have e1 : (u 1 / u 3) * (u 3 / u 1) = 1 := by field_simp
    have e2 := congrArg D e1
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at e2
    simp only [lam, derivative_ratio_valuation_dichotomy_main]
    field_simp
    field_simp at e2
    linear_combination e2
  have h_coord_proj_log : derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) = -(matrix_product_identity_implication * lam D u) := by
    rw [htc, h_log_growth]; field_simp
  have h0 := hu 0
  have h1 := hu 1
  have h2' := hu 2
  have h3 := hu 3
  have h_valuation_bound_7 : D (u 3 / u 1) = -(u 3 / u 1 * lam D u) := by
    have e : D (u 3 / u 1) = u 3 / u 1 * derivative_ratio_valuation_dichotomy_main D (u 3 / u 1) := by simp only [derivative_ratio_valuation_dichotomy_main]; field_simp
    rw [h_log_growth] at e
    linear_combination e
  have h_derivative_extension : D (u 2 / u 3) = -(u 2 / u 3 * (matrix_product_identity_implication * lam D u)) := by
    have e : D (u 2 / u 3) = u 2 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by simp only [derivative_ratio_valuation_dichotomy_main]; field_simp
    rw [h_coord_proj_log] at e
    linear_combination e
  set Z := (u 2 + u 3) / u 3 + u 2 / u 3 * matrix_product_identity_implication with morphism_evaluation_at_points
  have e0 : u 0 / u 1 = -1 - u 2 / u 3 * (u 3 / u 1) - u 3 / u 1 := by
    field_simp; linear_combination hsum
  have h_d_ratio : D (u 0 / u 1) = u 3 / u 1 * lam D u * Z := by
    rw [e0, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, h_valuation_bound_7, h_derivative_extension, morphism_evaluation_at_points]
    field_simp; ring
  have h_coord_projection_eq : derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) = u 3 / u 0 * lam D u * Z := by
    simp only [derivative_ratio_valuation_dichotomy_main]; rw [h_d_ratio]; field_simp
  have h_delta_bound_4 : 0 < w (u 3 / u 1) := by
    rw [zero_lt_iff]; simpa using div_ne_zero h3 h1
  have rho_cont_diff : w (u 3 / u 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simpa using h1))]; exact hle 3
  have h_pow_lt_one_2 : w matrix_product_identity_implication ^ 7 < 1 := by
    have e : w (u 2 / u 3 * matrix_product_identity_implication ^ 7) = w matrix_product_identity_implication ^ 7 := by
      rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul, map_pow]
    rw [e] at avg_point_eq
    refine lt_of_le_of_lt avg_point_eq (max_lt ?_ ?_)
    · rw [mul_div_assoc]
      have hq : Θ ^ 4 / w (u 3 / u 1) ^ 3 ≤ 1 := by
        rw [div_le_one₀ (pow_pos h_delta_bound_4 3)]
        calc Θ ^ 4 ≤ w (u 3 / u 1) ^ 4 := pow_le_pow_left₀ zero_le h_card_bound_7 4
          _ = w (u 3 / u 1) ^ 3 * w (u 3 / u 1) := pow_succ _ 3
          _ ≤ w (u 3 / u 1) ^ 3 * 1 := mul_le_mul_of_nonneg_left rho_cont_diff zero_le
          _ = _ := mul_one _
      calc w 2 ^ 7 * (Θ ^ 4 / w (u 3 / u 1) ^ 3) ≤ w 2 ^ 7 * 1 :=
            mul_le_mul_of_nonneg_left hq zero_le
        _ = w 2 ^ 7 := mul_one _
        _ < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le mf_height_exponent_bound 7) (pow_lt_one₀ zero_le h2 (by norm_num))
  have h_matrix_product_lt_one : w matrix_product_identity_implication < 1 := by
    by_contra hh
    exact absurd h_pow_lt_one_2 (not_lt.mpr (one_le_pow₀ (not_lt.mp hh)))
  have hq_inv : 0 < w (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7) / norm_sup w u ^ 2 := by
    have hn : norm_sup w u ≠ 0 := by rw [← hP]; simpa using h1
    have hp : u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7 ≠ 0 := by
      have : derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ≠ 0 := is_homogeneous
      exact mul_ne_zero (mul_ne_zero h1 h3) (pow_ne_zero _ this)
    rw [zero_lt_iff]
    exact div_ne_zero (by simpa using hp) (pow_ne_zero _ hn)
  have h_log_sum_two_three : u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7 =
      (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7) * (-(u 2 / u 1) * matrix_product_identity_implication ^ 7) := by
    rw [h_coord_proj_log]; simp only [lam]; field_simp
  have h_norm_eq_5 : w (-(u 2 / u 1) * matrix_product_identity_implication ^ 7) < 1 := by
    rw [map_mul, Valuation.map_neg, map_div₀, h23, map_pow]
    calc w (u 3) / w (u 1) * w matrix_product_identity_implication ^ 7 ≤ 1 * w matrix_product_identity_implication ^ 7 :=
          mul_le_mul_of_nonneg_right (by rw [← map_div₀]; exact rho_cont_diff) zero_le
      _ = w matrix_product_identity_implication ^ 7 := one_mul _
      _ < 1 := h_pow_lt_one_2
  have h_pp_eq_e2 : pp D w u 2 3 < pp D w u 1 3 := by
    unfold pp
    rw [h_log_sum_two_three, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right hq_inv h_norm_eq_5
  have h_upper_unipotent_apply : u 0 * u 1 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 7 =
      (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7) * ((u 3 / u 0) ^ 6 * Z ^ 7) := by
    rw [h_coord_projection_eq]; simp only [lam]; field_simp
  have cone_span_set : w Z < 1 := by
    calc w Z ≤ max (w ((u 2 + u 3) / u 3)) (w (u 2 / u 3 * matrix_product_identity_implication)) := Valuation.map_add _ _ _
      _ < 1 := by
        refine max_lt ?_ ?_
        · rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (by simpa using h3))]; exact hc
        · rw [map_mul, map_div₀, h23, div_self (by simpa using h3), one_mul]; exact h_matrix_product_lt_one
  have h_weyl_entries : w ((u 3 / u 0) ^ 6 * Z ^ 7) < 1 := by
    rw [map_mul, map_pow, map_pow]
    have : w (u 3 / u 0) ≤ 1 := by rw [map_div₀, height_zero_one_bound, ← map_div₀]; exact rho_cont_diff
    calc w (u 3 / u 0) ^ 6 * w Z ^ 7 ≤ 1 * w Z ^ 7 :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ zero_le this) zero_le
      _ = w Z ^ 7 := one_mul _
      _ < 1 := pow_lt_one₀ zero_le cone_span_set (by norm_num)
  have p_inverse_properties : pp D w u 0 1 < pp D w u 1 3 := by
    unfold pp
    rw [h_upper_unipotent_apply, map_mul, mul_div_right_comm]
    exact mul_lt_of_lt_one_right hq_inv h_weyl_entries
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm bounded_height_framework.valuation_dichotomy_main.pair_sup
  exact lt_of_lt_of_le (max_lt p_inverse_properties h_pp_eq_e2)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))

theorem valuation_at_two_lt_one {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have hs : S.base_valuation (2 : F) < 1 := by simpa using S.small
  have e : S.w d 2 = S.base_valuation 2 := by
    apply valuation_determines_element_valuation_map_and_derivation_transfer ((Valuation.ne_zero_iff _).mpr h_pow_le_pow_6)
      ((Valuation.ne_zero_iff _).mpr h_pow_le_pow_6) (S.size d 2)
    rw [S.valuation_int_zero]
    simpa [map_ofNat] using S.const d 2
  rw [e]
  exact hs

theorem condition_invariant_under_permutation_permutation_invariance_and_valuation_equivalence {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (h : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (π : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ π) where
  eq := by rw [← h.eq]; exact Equiv.sum_comp π u
  ne i := h.ne (π i)
  off i j hij := h.off (π i) (π j) (π.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, hij⟩ := h.coprime_quadruple_derivative_nonzero
    exact ⟨π.symm i, π.symm j, by simpa using hij⟩

theorem triangle_inequality_permutation_invariance_and_valuation_equivalence {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (E E' : F) :
    bounded_height_framework.valuation_dichotomy_main.valuation_lt_r w v E ≤ max (bounded_height_framework.valuation_dichotomy_main.valuation_lt_r w v E') (bounded_height_framework.valuation_dichotomy_main.valuation_lt_r w v (E - E')) := by
  have key : ∀ X, bounded_height_framework.valuation_dichotomy_main.valuation_lt_r w v X = (w ((∏ i, v i) ^ 2 / v 0) * w X ^ 7) ^ 7 := by
    intro X
    unfold bounded_height_framework.valuation_dichotomy_main.valuation_lt_r
    rw [mul_div_right_comm, map_mul, map_pow]
  have hm : Monotone fun x : Γ => (w ((∏ i, v i) ^ 2 / v 0) * x ^ 7) ^ 7 := by
    intro a b hab
    dsimp only
    gcongr
  have hE : w E ≤ max (w E') (w (E - E')) := by
    have := w.map_add E' (E - E')
    rwa [add_sub_cancel] at this
  rw [key, key, key]
  exact (hm hE).trans hm.map_max.le


theorem preserved_under_permutation : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    ∀ y (d : (C.S y).Dir) (σ : Perm (Fin 4)),
      main_arithmetic_geometry_results D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ σ) := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C y d σ τ E hE
  have h2 := valuation_at_two_lt_one (C.S y) d
  have hap := (C.S y).ap d
  have hfr := C.frob y d
  have hπ : (u ∘ ⇑σ) ∘ ⇑τ = u ∘ ⇑(σ * τ) := rfl
  rw [hπ] at hE ⊢
  have hS := hG.1.2.1 K F D u sub_equiv_inductive_4 _ _ _ h2 hap hfr
  rw [hS.2.1 σ]
  have hex : ∃ c : Perm (Fin 4) × F, c.1 0 = (σ * τ) 0 ∧
      bounded_height_framework.valuation_dichotomy_main.solution_form D ((C.S y).w d) ((C.S y).δ d) (C.q y d) (u ∘ ⇑c.1) c.2 :=
    ⟨(σ * τ, E), rfl, hE⟩
  have norm_sq_le_bound := (hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C).2 y d ((σ * τ) 0)
  unfold bounded_height_framework.valuation_dichotomy_main.normed_field_to_absolute_value_eq_norm at norm_sq_le_bound
  rw [dif_pos hex] at norm_sq_le_bound
  obtain ⟨hc0, hc⟩ := hex.choose_spec
  have hN := (hG.1.2.2.2.1 K F D (u ∘ ⇑(σ * τ)) (condition_invariant_under_permutation_permutation_invariance_and_valuation_equivalence sub_equiv_inductive_4 _) _ _ _ h2 hap
    hfr).2 E hE
  have hρ : ((σ * τ)⁻¹ * hex.choose.1) 0 = 0 := by
    rw [Perm.mul_apply, hc0]
    exact Equiv.symm_apply_apply (σ * τ) 0
  have hcomp :
      (u ∘ ⇑(σ * τ)) ∘ ⇑((σ * τ)⁻¹ * hex.choose.1) = u ∘ ⇑hex.choose.1 := by
    funext i
    simp [Perm.mul_apply]
  have h1 := hN.2 ((σ * τ)⁻¹ * hex.choose.1) hex.choose.2 hρ (by rw [hcomp]; exact hc)
  rw [hS.2.1 (σ * τ)] at h1
  have heq : bounded_height_framework.valuation_dichotomy_main.valuation_lt_r ((C.S y).w d) (u ∘ ⇑(σ * τ)) hex.choose.2 =
      bounded_height_framework.valuation_dichotomy_main.valuation_lt_r ((C.S y).w d) (u ∘ ⇑hex.choose.1) hex.choose.2 := by
    simp only [bounded_height_framework.valuation_dichotomy_main.valuation_lt_r, Function.comp_apply, Equiv.prod_comp, hc0]
  have hpos : 0 < bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S y).w d) ((C.S y).δ d) u := zero_lt_iff.mpr hS.1
  calc _ ≤ max (bounded_height_framework.valuation_dichotomy_main.valuation_lt_r ((C.S y).w d) (u ∘ ⇑(σ * τ)) hex.choose.2)
        (bounded_height_framework.valuation_dichotomy_main.valuation_lt_r ((C.S y).w d) (u ∘ ⇑(σ * τ)) (E - hex.choose.2)) :=
        triangle_inequality_permutation_invariance_and_valuation_equivalence _ _ _ _
    _ ≤ (C.S y).w d 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S y).w d) ((C.S y).δ d) u :=
        max_le (heq ▸ norm_sq_le_bound) h1
    _ < _ := mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le' h2 (by norm_num))

theorem invariant_under_permutation_permutation_invariance_and_valuation_equivalence {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (sub_equiv_inductive_4 : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) := by
  obtain ⟨heq, kernel_nonzero_3, hoff, i, j, hij⟩ := sub_equiv_inductive_4
  refine ⟨?_, fun k => kernel_nonzero_3 (σ k), fun k l h => hoff (σ k) (σ l) (σ.injective.ne h),
    σ.symm i, σ.symm j, by simpa using hij⟩
  show ∑ k, u (σ k) = 0
  rw [Equiv.sum_comp σ u]
  exact heq

theorem sup_invariant_under_permutation_permutation_invariance_and_valuation_equivalence (f : Fin 4 → Γ) (σ : Perm (Fin 4)) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem double_sup_invariant_under_permutation (g : Fin 4 → Fin 4 → Γ) (σ : Perm (Fin 4)) :
    (Finset.univ.sup fun c : Fin 4 × Fin 4 => g (σ c.1) (σ c.2)) =
      Finset.univ.sup fun c : Fin 4 × Fin 4 => g c.1 c.2 := by
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => g c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => g (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem permutation_invariant_permutation_invariance_and_valuation_equivalence {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u :=
  sup_invariant_under_permutation_permutation_invariance_and_valuation_equivalence (fun i => w (u i)) σ

theorem pp_permutation_equivariance_permutation_invariance_and_valuation_equivalence {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    bounded_height_framework.valuation_dichotomy_main.pp D w (u ∘ σ) i j = bounded_height_framework.valuation_dichotomy_main.pp D w u (σ i) (σ j) := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [permutation_invariant_permutation_invariance_and_valuation_equivalence]
  rfl

theorem permutation_invariant_permutation_invariance_and_valuation_equivalence_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ σ) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  simp only [pp_permutation_equivariance_permutation_invariance_and_valuation_equivalence]
  exact double_sup_invariant_under_permutation (fun i j => bounded_height_framework.valuation_dichotomy_main.pp D w u i j) σ

theorem valuation_of_invariant : bounded_by_power_set → type_c fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → approximation_sequence 2 w δ → q_add_mul_structure w δ q → main_arithmetic_geometry_results D w δ q u → main_arithmetic_geometry_results D w δ q (swap_last_two u) →
    bounded_height_framework.valuation_dichotomy_main.witt_congruence_pair D w u → w (sum_ratio_term D δ (swap_last_two u)) = w (sum_ratio_term D δ u) := by
  intro hG K F _ _ _ _ _ D u sub_equiv_inductive_4 w δ q h2 hA hF h_covering_condition h_extra_cond hN
  have h_group_prop := hG.1.2.2.2.2.2
  have h_axioms_conj := hG.1.2.1
  set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with h_c_def_4
  have hac : swap_last_two u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [swap_last_two, h_c_def_4, swap_apply_of_ne_of_ne]
  have hc0 : c 0 = 2 := by simp [h_c_def_4, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1 : c 1 = 3 := by simp [h_c_def_4, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have norm_inv_two_complex_le_one : c 2 = 0 := by simp [h_c_def_4, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3 : c 3 = 1 := by simp [h_c_def_4, Perm.mul_apply, swap_apply_of_ne_of_ne]
  rw [hac] at h_extra_cond ⊢
  have sub_equiv_inductive_5 : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ c) := invariant_under_permutation_permutation_invariance_and_valuation_equivalence sub_equiv_inductive_4 c
  have h_log_sum_two_three : u 2 + u 3 = -(u 0 + u 1) := by
    have := sub_equiv_inductive_4.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have hnA : norm_sup w (u ∘ c) = norm_sup w u := permutation_invariant_permutation_invariance_and_valuation_equivalence w u c
  have hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ c) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := permutation_invariant_permutation_invariance_and_valuation_equivalence_2 D w u c
  have hnn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ c) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
    unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
    rw [pp_permutation_equivariance_permutation_invariance_and_valuation_equivalence, pp_permutation_equivariance_permutation_invariance_and_valuation_equivalence, hc0, hc1, norm_inv_two_complex_le_one, hc3]
    exact max_comm _ _
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w (u ∘ c) = min_pair_ratio w u := by
    unfold min_pair_ratio
    rw [hnA]
    simp only [Function.comp_apply, hc0, hc1, norm_inv_two_complex_le_one, hc3]
    rw [min_comm]
  have h_norm_convergence : bounded_height_framework.valuation_dichotomy_main.witt_congruence_pair D w (u ∘ c) := by
    obtain ⟨h1, h2', h3⟩ := hN
    refine ⟨by rw [hnn, hep]; exact h1, ?_, ?_⟩
    · simp only [Function.comp_apply, hc0, hc1]
      rw [h_log_sum_two_three, Valuation.map_neg]; exact h3
    · simp only [Function.comp_apply, hc0, hc1, hc3]
      rw [h_log_sum_two_three, Valuation.map_neg]; exact h2'
  obtain ⟨hR, -⟩ := (h_group_prop K F D u sub_equiv_inductive_4 w δ q h2 hA hF h_covering_condition hN.1).2.2 hN
  obtain ⟨hRA, -⟩ := (h_group_prop K F D (u ∘ c) sub_equiv_inductive_5 w δ q h2 hA hF h_extra_cond
    (by rw [hnn, hep]; exact hN.1)).2.2 h_norm_convergence
  obtain ⟨r_nonneg, r_sigma_pos, -⟩ := h_axioms_conj K F D u sub_equiv_inductive_4 w δ q h2 hA hF
  have hjs : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u = bounded_height_framework.valuation_dichotomy_main.case_bound D w δ (u ∘ c) := by
    have e : (min_pair_ratio w u * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) ^ 6 * bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u ^ 8 =
        (min_pair_ratio w u * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) ^ 6 * bounded_height_framework.valuation_dichotomy_main.case_bound D w δ (u ∘ c) ^ 8 := by
      rw [← hR, ← r_sigma_pos c, hRA, eval2_homogeneous_scaling_compatible_embedding_lifting, hep]
    have h0 : (min_pair_ratio w u * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) ^ 6 ≠ 0 := by
      intro h0; apply r_nonneg; rw [hR, h0, zero_mul]
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp (mul_left_cancel₀ h0 e)
  unfold bounded_height_framework.valuation_dichotomy_main.case_bound at hjs
  rw [if_pos hN, if_pos h_norm_convergence, hnA] at hjs
  have hP : (∏ i, (u ∘ c) i) = ∏ i, u i := Equiv.prod_comp c u
  rw [hP, map_mul, map_mul, map_pow, map_pow] at hjs
  have norm_nonzero_3 : norm_sup w u ^ 3 ≠ 0 := by
    refine pow_ne_zero 3 (ne_of_gt (lt_of_lt_of_le ?_
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))))
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (sub_equiv_inductive_4.ne 0))
  have hpr : w (∏ i, u i) ≠ 0 :=
    (Valuation.ne_zero_iff w).mpr (Finset.prod_ne_zero_iff.mpr fun i _ => sub_equiv_inductive_4.ne i)
  have h_weight_3 := mul_left_cancel₀ hpr (mul_right_cancel₀ norm_nonzero_3 hjs)
  exact ((pow_left_inj₀ zero_le zero_le (by norm_num)).mp h_weight_3).symm

theorem ratio_in_set_permutation_invariance_and_valuation_equivalence {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (a b : Fin 4 × Fin 4)
    (ha : u a.1 * u a.2 * derivative_ratio_valuation_dichotomy_main D (u a.1 / u a.2) ^ 7 ≠ 0)
    (hb : u b.1 * u b.2 * derivative_ratio_valuation_dichotomy_main D (u b.1 / u b.2) ^ 7 ≠ 0) :
    u b.1 * u b.2 * derivative_ratio_valuation_dichotomy_main D (u b.1 / u b.2) ^ 7 / (u a.1 * u a.2 * derivative_ratio_valuation_dichotomy_main D (u a.1 / u a.2) ^ 7) ∈
      permuted_extended_span_set D δ q u := by
  have construct_step_element := fun i => base_list_membership_in_power_set (q := q) (closure_under_operations_valuation_map_and_derivation_transfer D δ u i 0 0).2.1
  have h_base_list_membership := fun i j => base_list_membership_in_power_set (q := q) (closure_under_operations_valuation_map_and_derivation_transfer D δ u i j 0).2.2.2.1
  have is_algebraic_relation := fun i j => degree_product_bound_valuation_map_and_derivation_transfer (degree_product_bound_valuation_map_and_derivation_transfer (construct_step_element i) (construct_step_element j))
    (degree_power_bound (h_base_list_membership i j) 7)
  exact membership_in_solution_set (degree_quotient_bound (is_algebraic_relation b.1 b.2) (is_algebraic_relation a.1 a.2)) (by norm_num)
    (div_ne_zero hb ha)

theorem pp_order_preserved_under_equivalence {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : valuation_pair_shift_condition w w' (permuted_extended_span_set D δ q u) len) (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4 × Fin 4) (h : bounded_height_framework.valuation_dichotomy_main.pp D w u a.1 a.2 < bounded_height_framework.valuation_dichotomy_main.pp D w u b.1 b.2) :
    bounded_height_framework.valuation_dichotomy_main.pp D w' u a.1 a.2 < bounded_height_framework.valuation_dichotomy_main.pp D w' u b.1 b.2 := by
  have key : ∀ v : Valuation F Γ, bounded_height_framework.valuation_dichotomy_main.pp D v u a.1 a.2 < bounded_height_framework.valuation_dichotomy_main.pp D v u b.1 b.2 ↔
      v (u a.1 * u a.2 * derivative_ratio_valuation_dichotomy_main D (u a.1 / u a.2) ^ 7) <
        v (u b.1 * u b.2 * derivative_ratio_valuation_dichotomy_main D (u b.1 / u b.2) ^ 7) := by
    intro v
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    have h0 : 0 < norm_sup v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  have hb : u b.1 * u b.2 * derivative_ratio_valuation_dichotomy_main D (u b.1 / u b.2) ^ 7 ≠ 0 := by
    intro e
    rw [e, map_zero] at h
    exact not_lt_zero h
  by_cases ha : u a.1 * u a.2 * derivative_ratio_valuation_dichotomy_main D (u a.1 / u a.2) ^ 7 = 0
  · rw [ha, map_zero]
    exact zero_lt_iff.mpr (by simpa using hb)
  · rw [← not_le] at h ⊢
    rwa [← valuation_pair_order_preservation hT ha (ratio_in_set_permutation_invariance_and_valuation_equivalence D δ q u a b ha hb)]

theorem preserved_under_valuation_equivalence {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w w' : Valuation F Γ} {δ q : F → F} {len : ℝ} {u : Fin 4 → F}
    (hT : valuation_pair_shift_condition w w' (permuted_extended_span_set D δ q u) len) (sub_equiv_inductive_4 : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (h : bounded_height_framework.valuation_dichotomy_main.witt_congruence_pair D w u) : bounded_height_framework.valuation_dichotomy_main.witt_congruence_pair D w' u := by
  obtain ⟨h1, h2, h3⟩ := h
  have hu := sub_equiv_inductive_4.ne
  have indicator_bounded : u 0 + u 1 ≠ 0 := sub_equiv_inductive_4.off 0 1 (by decide)
  have definable_by_bounded_degree_polynomials := base_list_membership_in_power_set (q := q) (closure_under_operations_valuation_map_and_derivation_transfer D δ u 0 1 0).2.2.1
  have tr : ∀ i, w (u 0 + u 1) < w (u i) → w' (u 0 + u 1) < w' (u i) := by
    intro i hi
    rw [← not_le] at hi ⊢
    rwa [← valuation_pair_order_preservation hT indicator_bounded (membership_in_solution_set (degree_quotient_bound
      (base_list_membership_in_power_set (q := q) (closure_under_operations_valuation_map_and_derivation_transfer D δ u i 0 0).2.1) definable_by_bounded_degree_polynomials) (by norm_num)
      (div_ne_zero (hu i) indicator_bounded))]
  refine ⟨?_, tr 1 h2, tr 3 h3⟩
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm bounded_height_framework.valuation_dichotomy_main.pair_sup at h1 ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h1
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (pp_order_preserved_under_equivalence hT hu (0, 1) c hc.1)
    (pp_order_preserved_under_equivalence hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w' u c.1 c.2)
      (Finset.mem_univ c))

theorem valuation_at_two_equals_and_lt_one {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 = S.base_valuation 2 ∧ S.base_valuation 2 < 1 := by
  refine ⟨?_, ?_⟩
  · by_cases h0 : (2 : F) = 0
    · simp [h0]
    have hc : valuation_int_part (S.w d 2) = 0 := by
      have := S.const d 2
      rwa [map_ofNat] at this
    exact valuation_determines_element_valuation_map_and_derivation_transfer (by simpa using h0) (by simpa using h0) (S.size d 2)
      (by rw [hc, S.valuation_int_zero])
  · have := S.small
    simpa [Nat.cast_ofNat] using this

theorem derivation_val_inverse {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x : F} (hx : x ≠ 0) : derivative_ratio_valuation_dichotomy_main D x⁻¹ = -derivative_ratio_valuation_dichotomy_main D x := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem valuation_ratio_equivalence (a b J L Θ : Γ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (b * J / L) ^ 2 = Θ * (b / a) ↔ (a * J / L) ^ 2 / (a / b) = Θ := by
  rw [div_eq_iff (div_ne_zero ha hb)]
  constructor <;> intro h <;> field_simp at h ⊢ <;> exact h

theorem valuation_permuted_ratio_equivalence {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) (Θ : Γ)
    (hj : w (sum_ratio_term D δ (swap_last_two u)) = w (sum_ratio_term D δ u)) :
    w (u 3 * sum_ratio_term D δ (swap_last_two u) / lam D (swap_last_two u)) ^ 2 = Θ * w (u 3 / u 1) ↔
      w ((u 1 * sum_ratio_term D δ u / lam D u) ^ 2 / (u 1 / u 3)) = Θ := by
  have h13 : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hl : lam D (swap_last_two u) = -lam D u := by
    show derivative_ratio_valuation_dichotomy_main D (u 3 / u 1) = -derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)
    rw [← inv_div]
    exact derivation_val_inverse D h13
  rw [hl, div_neg, Valuation.map_neg]
  simp only [map_div₀, map_mul, map_pow, hj]
  exact valuation_ratio_equivalence _ _ _ _ _ ((Valuation.ne_zero_iff w).mpr (hu 1))
    ((Valuation.ne_zero_iff w).mpr (hu 3))

end edge_propagation_one_symmetric

theorem edge_propagation_one_to_reversed : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, min_pair_ratio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → valuation_int_part L = 0 → Θ ≠ 0 → valuation_int_part Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).base_valuation 2 → Θ ≤ (C.S y').base_valuation 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → sorted_index_map ((C.S y).w d) u = u →
      (C.S y).w d (u 1) = norm_sup ((C.S y).w d) u → (C.S y).w d (u 2 + u 3) < (C.S y).w d (u 3) →
      single_map_equivalence_data D ((C.S y').w d') ((C.S y').δ d') (swap_last_two u) Θ := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d y' d' hE h2 h2' h1 e hP hc
  obtain ⟨hδ, hq, len, -, h_one_le_t_pow⟩ := C.edge _ _ hE
  have hT : valuation_pair_shift_condition ((C.S y).w d) ((C.S y').w d')
      (permuted_extended_span_set D ((C.S y).δ d) (C.q y d) u) len := h_one_le_t_pow
  have h_delta_prime_bound : (C.S y).δ d = (C.S y').δ d' := hδ
  have hq' : C.q y d = C.q y' d' := hq
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  obtain ⟨h_val_at_two, h_val_eq_3⟩ := edge_propagation_one_symmetric.valuation_at_two_equals_and_lt_one (C.S y) d
  obtain ⟨h_val_eq_2, h_val_eq_lt_one⟩ := edge_propagation_one_symmetric.valuation_at_two_equals_and_lt_one (C.S y') d'
  have exists_lift_with_decomposition : (C.S y).w d 2 < 1 := h_val_at_two ▸ h_val_eq_3
  have h_pullback_base : (C.S y').w d' 2 < 1 := h_val_eq_2 ▸ h_val_eq_lt_one
  have weight_bound_6 : Θ ≤ (C.S y).w d 2 := h_val_at_two ▸ h2
  have h_coeff_eq_9 := h1
  unfold bounded_height_framework.valuation_dichotomy_main.One at h_coeff_eq_9
  rw [e] at h_coeff_eq_9
  obtain ⟨complexification_tensor_lift, -, -, h_analytic_on_nhd⟩ := h_coeff_eq_9
  have hl : (C.S y).w d (lam D u) ≠ 0 := fun h0 => hL (by rw [← complexification_tensor_lift, h0])
  have hnn := edge_propagation_one_symmetric.strict_inequality_under_valuation_conditions sub_equiv_inductive_4 ((C.S y).w d) ((C.S y).δ d) Θ exists_lift_with_decomposition weight_bound_6 hl hP hc h_analytic_on_nhd
  have h_upper_unipotent_apply : u 0 + u 1 = -(u 2 + u 3) := by
    have := sub_equiv_inductive_4.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
  have h31 : (C.S y).w d (u 3) ≤ (C.S y).w d (u 1) := (valuation_max_characterization _ u 1).mp hP 3
  have hN : bounded_height_framework.valuation_dichotomy_main.witt_congruence_pair D ((C.S y).w d) u :=
    ⟨hnn, by rw [h_upper_unipotent_apply, Valuation.map_neg]; exact lt_of_lt_of_le hc h31,
      by rw [h_upper_unipotent_apply, Valuation.map_neg]; exact hc⟩
  have hN' : bounded_height_framework.valuation_dichotomy_main.witt_congruence_pair D ((C.S y').w d') u := edge_propagation_one_symmetric.preserved_under_valuation_equivalence hT sub_equiv_inductive_4 hN
  set c : Perm (Fin 4) := swap 0 2 * swap 1 3 with h_c_def_4
  have hac : swap_last_two u = u ∘ ⇑c := by
    funext i; fin_cases i <;> simp [swap_last_two, h_c_def_4, swap_apply_of_ne_of_ne]
  have hc0 : c 0 = 2 := by simp [h_c_def_4, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc1 : c 1 = 3 := by simp [h_c_def_4, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have hc3 : c 3 = 1 := by simp [h_c_def_4, Perm.mul_apply, swap_apply_of_ne_of_ne]
  have h_preserved_under_perm := edge_propagation_one_symmetric.preserved_under_permutation hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y d 1
  have preserved_under_perm := edge_propagation_one_symmetric.preserved_under_permutation hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y d c
  have h_perm_preserved := edge_propagation_one_symmetric.preserved_under_permutation hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y' d' 1
  have h_permutation_invariance := edge_propagation_one_symmetric.preserved_under_permutation hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y' d' c
  rw [← hac] at preserved_under_perm h_permutation_invariance
  simp only [Perm.coe_one, Function.comp_id] at h_preserved_under_perm h_perm_preserved
  have left_kernel_of_one_minus_eps := edge_propagation_one_symmetric.valuation_of_invariant hG K F D u sub_equiv_inductive_4 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
    exists_lift_with_decomposition ((C.S y).ap d) (C.frob y d) h_preserved_under_perm preserved_under_perm hN
  have hJ' := edge_propagation_one_symmetric.valuation_of_invariant hG K F D u sub_equiv_inductive_4 ((C.S y').w d') ((C.S y').δ d')
    (C.q y' d') h_pullback_base ((C.S y').ap d') (C.frob y' d') h_perm_preserved h_permutation_invariance hN'
  rw [← h_delta_prime_bound] at hJ'
  have dense_range_linear_functional_approximation : approximation_sequence 2 ((C.S y').w d') ((C.S y).δ d) := by rw [h_delta_prime_bound]; exact (C.S y').ap d'
  rw [← h_delta_prime_bound, hac]
  refine valuation_transfer_with_permutation c hT sub_equiv_inductive_4 h_pow_le_pow_6 ((C.S y).ap d) dense_range_linear_functional_approximation h_int_part_zero (fun hPc hh => ?_)
    (by rw [← hac]; exact h_analytic_on_nhd)
  obtain ⟨-, -, -, -, shifted_cl_index⟩ := hh hPc
  simp only [Function.comp_apply, hc0, hc1, hc3, ← hac] at shifted_cl_index ⊢
  rw [if_pos hc] at shifted_cl_index
  have hb : ∀ i, u i ≠ 0 := sub_equiv_inductive_4.ne
  have construct_step_element : ∀ i, u i = 0 ∨ u i ∈ bounded_integer_span_derivation_valuation_complex 1 (combined_list D ((C.S y).δ d) (C.q y d) u) := fun i =>
    base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D _ u i 0 0).2.1
  have h_sum_ratio_mem : sum_ratio_term D ((C.S y).δ d) u = 0 ∨
      sum_ratio_term D ((C.S y).δ d) u ∈ bounded_integer_span_derivation_valuation_complex 1 (combined_list D ((C.S y).δ d) (C.q y d) u) :=
    base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D _ u 0 0 0).2.2.2.2.2
  have p_adic_polynomial_bound_closure : lam D u = 0 ∨ lam D u ∈ bounded_integer_span_derivation_valuation_complex 1 (combined_list D ((C.S y).δ d) (C.q y d) u) :=
    base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D _ u 1 3 0).2.2.2.1
  have as_ideal_in_x := (edge_propagation_one_symmetric.valuation_permuted_ratio_equivalence D _ _ hb Θ left_kernel_of_one_minus_eps).mp shifted_cl_index
  refine ⟨(u 1 * sum_ratio_term D ((C.S y).δ d) u / lam D u) ^ 2 / (u 1 / u 3), degree_quotient_bound
    (degree_power_bound (degree_quotient_bound (degree_product_bound_valuation_map_and_derivation_transfer (construct_step_element 1) h_sum_ratio_mem) p_adic_polynomial_bound_closure) 2)
    (degree_quotient_bound (construct_step_element 1) (construct_step_element 3)), fun h0 => hΘ (by rw [← as_ideal_in_x, h0, map_zero]), as_ideal_in_x,
    fun hX' => ?_⟩
  have hc' : (C.S y').w d' (u 2 + u 3) < (C.S y').w d' (u 3) := by
    have := hN'.2.2; rwa [h_upper_unipotent_apply, Valuation.map_neg] at this
  rw [if_pos hc']
  exact (edge_propagation_one_symmetric.valuation_permuted_ratio_equivalence D _ _ hb Θ hJ').mpr hX'

theorem edge_propagation_one_symmetric : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, min_pair_ratio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ L Θ, L ≠ 0 → valuation_int_part L = 0 → Θ ≠ 0 → valuation_int_part Θ = 0 →
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → Θ ≤ (C.S y).base_valuation 2 → Θ ≤ (C.S y').base_valuation 2 →
      One D ((C.S y).w d) ((C.S y).δ d) u L Θ → One D ((C.S y').w d') ((C.S y').δ d') u L Θ := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d y' d' hE h2 h2' h1
  obtain ⟨hδ, -, len, -, h_one_le_t_pow⟩ := C.edge _ _ hE
  have hT : valuation_pair_shift_condition ((C.S y).w d) ((C.S y').w d')
      (permuted_extended_span_set D ((C.S y).δ d) (C.q y d) u) len := h_one_le_t_pow
  have h_delta_prime_bound : (C.S y).δ d = (C.S y').δ d' := hδ
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have dense_range_linear_functional_approximation : approximation_sequence 2 ((C.S y').w d') ((C.S y).δ d) := by rw [h_delta_prime_bound]; exact (C.S y').ap d'
  rw [← h_delta_prime_bound]
  refine one_case_valuation_transfer hT sub_equiv_inductive_4 h_pow_le_pow_6 ((C.S y).ap d) dense_range_linear_functional_approximation hL h_covering_condition hΘ h_int_part_zero (fun e hP hc => ?_) h1
  rw [h_delta_prime_bound]
  exact edge_propagation_one_to_reversed hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C hx L Θ hL h_covering_condition hΘ h_int_part_zero y d y' d' hE
    h2 h2' h1 e hP hc

theorem head_in_generated_list {F : Type} [Field F] (N : ℕ) (hN : 1 ≤ N) (a : F) (l : List F) :
    a ∈ bounded_integer_span_derivation_valuation_complex N (a :: l) := by
  refine ⟨fun i => if i.val = 0 then 1 else 0, fun i => ?_, ?_⟩
  · dsimp only
    split_ifs <;> simp <;> exact_mod_cast hN
  · rw [Finset.prod_eq_single (⟨0, by simp⟩ : Fin (a :: l).length)]
    · simp
    · intro b _ hb
      have : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h

theorem two_in_derivation_set {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) : (2 : F) ∈ permuted_extended_span_set D δ q u := by
  unfold permuted_extended_span_set bounded_height_framework.valuation_dichotomy_main.test_list
  rw [List.cons_append]
  exact head_in_generated_list 400 (by norm_num) 2 _

theorem valuation_injective_on_gamma (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : log_cubed_bound a = log_cubed_bound b)
    (ho : valuation_int_part a = valuation_int_part b) : a = b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  have h1 : (ofLex (Multiplicative.toAdd a')).1 = (ofLex (Multiplicative.toAdd b')).1 := by
    simpa [log_cubed_bound] using hl
  have h2 : (ofLex (Multiplicative.toAdd a')).2 = (ofLex (Multiplicative.toAdd b')).2 := by
    simpa [valuation_int_part] using ho
  have h3 : a' = b' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext h1 h2
  rw [h3]

theorem uniform_valuation_on_graph {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) {B : Set F} (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (x y : C.V) :
    (C.S x).base_valuation 2 = (C.S y).base_valuation 2 := by
  have h2K : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have h2 : (2 : F) ≠ 0 := by
    rw [h2K]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have specialized_chart_implication : ∀ (z : C.V) d, valuation_int_part ((C.S z).w d 2) = 0 := fun z d => by
    rw [h2K]
    exact (C.S z).const d 2
  have hlg : ∀ z, log_cubed_bound ((C.S z).base_valuation 2) = log_cubed_bound ((C.S C.root).base_valuation 2) := by
    intro z
    induction C.conn z with
    | refl => rfl
    | tail _ hst ih =>
      obtain ⟨e, e', he⟩ := hst
      obtain ⟨_, _, len, _, hT⟩ := C.edge _ _ he
      have hE := (hT 2 (two_in_derivation_set D _ _ u)).2.1
      simp only [specialized_chart_implication, Int.cast_zero, mul_zero, sub_zero] at hE
      rw [← ih, ← (C.S _).size e' 2, hE, (C.S _).size e 2]
  apply valuation_injective_on_gamma _ _ ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
  · rw [hlg x, hlg y]
  · rw [(C.S x).valuation_int_zero 2, (C.S y).valuation_int_zero 2]


theorem derivation_val_quotient {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem max_power_bound {c α β x y t z : Γ} (hc : c < 1) (hα : α ≤ c) (hβ : β ≤ c)
    (ht : t ≤ max x y) (hz : z ≤ max (α * x) (β * y)) :
    max (α * β * t ^ 7) (z ^ 7) ≤ c * max (α * x ^ 7) (β * y ^ 7) := by
  have h_c6_eq : c ^ 6 ≤ c := by
    rw [pow_succ]
    exact mul_le_of_le_one_left' (pow_le_one' hc.le 5)
  apply max_le
  · rcases le_total y x with h | h
    · rw [max_eq_left h] at ht
      calc α * β * t ^ 7 ≤ α * c * x ^ 7 :=
            mul_le_mul' (mul_le_mul_right hβ α) (pow_le_pow_left' ht 7)
        _ = c * (α * x ^ 7) := by rw [mul_comm α c, mul_assoc]
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at ht
      calc α * β * t ^ 7 ≤ c * β * y ^ 7 :=
            mul_le_mul' (mul_le_mul_left hα β) (pow_le_pow_left' ht 7)
        _ = c * (β * y ^ 7) := by rw [mul_assoc]
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_right _ _) c
  · rcases le_total (β * y) (α * x) with h | h
    · rw [max_eq_left h] at hz
      calc z ^ 7 ≤ (α * x) ^ 7 := pow_le_pow_left' hz 7
        _ = α ^ 6 * (α * x ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c ^ 6 * (α * x ^ 7) := mul_le_mul_left (pow_le_pow_left' hα 6) _
        _ ≤ c * (α * x ^ 7) := mul_le_mul_left h_c6_eq _
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_left _ _) c
    · rw [max_eq_right h] at hz
      calc z ^ 7 ≤ (β * y) ^ 7 := pow_le_pow_left' hz 7
        _ = β ^ 6 * (β * y ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ c ^ 6 * (β * y ^ 7) := mul_le_mul_left (pow_le_pow_left' hβ 6) _
        _ ≤ c * (β * y ^ 7) := mul_le_mul_left h_c6_eq _
        _ ≤ c * max (α * x ^ 7) (β * y ^ 7) := mul_le_mul_right (le_max_right _ _) c

theorem valuation_strict_inequality_under_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ) (h2 : w 2 < 1)
    (hs : max (w (u 0)) (w (u 1)) ≤ w 2 * norm_sup w u) : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
  have ha0 := hu.ne 0
  have imaginary_part_inequality := hu.ne 1
  have main_implication_one_holds_number_theoretic_transfer := hu.ne 2
  have analytic_equiv_property_implication := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpos : 0 < norm_sup w u := lt_of_lt_of_le ((Valuation.pos_iff w).2 ha0) (hle 0)
  have h0 : w (u 0) ≤ w 2 * norm_sup w u := le_trans (le_max_left _ _) hs
  have h1 : w (u 1) ≤ w 2 * norm_sup w u := le_trans (le_max_right _ _) hs
  have derivation_valuation_transfer_from_hypotheses : w 2 * norm_sup w u < norm_sup w u := mul_lt_of_lt_one_left hpos h2
  have height_zero_one_bound : w (u 0 + u 1) < norm_sup w u := lt_of_le_of_lt (le_trans (w.map_add _ _) hs) derivation_valuation_transfer_from_hypotheses
  have h23 : w (u 2 + u 3) < norm_sup w u := by
    have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    rw [this, Valuation.map_neg]
    exact height_zero_one_bound
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => w (u i))
  have hi' : norm_sup w u = w (u i) := hi
  have pp_le_admissible_2 : w (u 2) = norm_sup w u ∧ w (u 3) = norm_sup w u := by
    fin_cases i
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h0) derivation_valuation_transfer_from_hypotheses) (lt_irrefl _)
    · exact absurd (lt_of_le_of_lt (hi'.trans_le h1) derivation_valuation_transfer_from_hypotheses) (lt_irrefl _)
    · have a : w (u 2) = norm_sup w u := hi'.symm
      refine ⟨a, le_antisymm (hle 3) ?_⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_left (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
    · have a : w (u 3) = norm_sup w u := hi'.symm
      refine ⟨le_antisymm (hle 2) ?_, a⟩
      by_contra hlt
      push Not at hlt
      have := w.map_add_eq_of_lt_right (x := u 2) (y := u 3) (by rw [a]; exact hlt)
      rw [this, a] at h23
      exact lt_irrefl _ h23
  obtain ⟨exists_lift_with_decomposition, h_decomp_5⟩ := pp_le_admissible_2
  have hα : w (u 0 / u 3) ≤ w 2 := by
    rw [map_div₀, h_decomp_5, div_le_iff₀ hpos]
    exact h0
  have hβ : w (u 1 / u 3) ≤ w 2 := by
    rw [map_div₀, h_decomp_5, div_le_iff₀ hpos]
    exact h1
  have ratio_maps_to_one : w (u 2 / u 3) = 1 := by rw [map_div₀, exists_lift_with_decomposition, h_decomp_5, div_self hpos.ne']
  have div_pow_anti_le : w (u 3 / u 2) = 1 := by rw [map_div₀, exists_lift_with_decomposition, h_decomp_5, div_self hpos.ne']
  have h_coord_projection_eq : derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) = derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) - derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by
    rw [derivation_val_quotient D ha0 imaginary_part_inequality, derivation_val_quotient D ha0 analytic_equiv_property_implication,
      derivation_val_quotient D imaginary_part_inequality analytic_equiv_property_implication]
    ring
  have h_coord_proj_log : derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) =
      -((u 0 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) + (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * (u 3 / u 2) := by
    rw [derivation_val_quotient D main_implication_one_holds_number_theoretic_transfer analytic_equiv_property_implication, derivation_val_quotient D ha0 analytic_equiv_property_implication,
      derivation_val_quotient D imaginary_part_inequality analytic_equiv_property_implication]
    unfold derivative_ratio_valuation_dichotomy_main
    have key : (D (u 2) / u 2 - D (u 3) / u 3) - (-((u 0 / u 3) * (D (u 0) / u 0 - D (u 3) / u 3) +
        (u 1 / u 3) * (D (u 1) / u 1 - D (u 3) / u 3)) * (u 3 / u 2)) =
        (D (u 0) + D (u 1) + D (u 2) + D (u 3)) / u 2 -
          D (u 3) * (u 0 + u 1 + u 2 + u 3) / (u 2 * u 3) := by
      field_simp
      ring
    rw [hD, hsum, zero_div, mul_zero, zero_div, sub_zero, sub_eq_zero] at key
    exact key
  have ht : w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
    rw [h_coord_projection_eq]
    exact w.map_sub _ _
  have hz : w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ≤ max (w (u 0 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)))
      (w (u 1 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
    rw [h_coord_proj_log, map_mul, div_pow_anti_le, mul_one, Valuation.map_neg]
    have := w.map_add (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) (u 1 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))
    rwa [map_mul, map_mul] at this
  have hb := max_power_bound h2 hα hβ ht hz
  have h_upper_unipotent_apply : pp D w u 0 1 = w (u 0 / u 3 * (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ^ 7) := by
    unfold pp
    rw [← h_decomp_5, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    ring
  have h_log_sum_two_three : pp D w u 2 3 = w (u 2 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7) := by
    unfold pp
    rw [← h_decomp_5, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have h_linear_rel : pp D w u 0 3 = w (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) ^ 7) := by
    unfold pp
    rw [← h_decomp_5, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  have dot_product_expand : pp D w u 1 3 = w (u 1 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7) := by
    unfold pp
    rw [← h_decomp_5, ← map_pow w (u 3) 2, ← map_div₀]
    congr 1
    field_simp
  rw [map_mul, map_mul, map_pow] at h_upper_unipotent_apply
  rw [map_mul, map_pow, ratio_maps_to_one, one_mul] at h_log_sum_two_three
  rw [map_mul, map_pow] at h_linear_rel dot_product_expand
  have hM : 0 < max (w (u 0 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) ^ 7)
      (w (u 1 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7) := by
    rcases hu.coprime_quadruple_derivative_nonzero with ⟨j, k, hjk⟩
    by_contra h_height_bound_9
    push Not at h_height_bound_9
    have hg0 : derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) = 0 := by
      have h := le_antisymm ((le_max_left _ _).trans h_height_bound_9) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left analytic_equiv_property_implication)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left ha0
    have hg1 : derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) = 0 := by
      have h := le_antisymm ((le_max_right _ _).trans h_height_bound_9) zero_le
      rw [mul_eq_zero, (Valuation.zero_iff w).trans (div_eq_zero_iff.trans (or_iff_left analytic_equiv_property_implication)),
        pow_eq_zero_iff (by norm_num), Valuation.zero_iff] at h
      exact h.resolve_left imaginary_part_inequality
    have hg2 : derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) = 0 := by rw [h_coord_proj_log, hg0, hg1]; ring
    have he : ∀ m, derivative_ratio_valuation_dichotomy_main D (u m) = derivative_ratio_valuation_dichotomy_main D (u 3) := by
      intro m
      fin_cases m
      · rw [derivation_val_quotient D ha0 analytic_equiv_property_implication, sub_eq_zero] at hg0; exact hg0
      · rw [derivation_val_quotient D imaginary_part_inequality analytic_equiv_property_implication, sub_eq_zero] at hg1; exact hg1
      · rw [derivation_val_quotient D main_implication_one_holds_number_theoretic_transfer analytic_equiv_property_implication, sub_eq_zero] at hg2; exact hg2
      · rfl
    have hq : u j / u k ≠ 0 := div_ne_zero (hu.ne j) (hu.ne k)
    have : D (u j / u k) = derivative_ratio_valuation_dichotomy_main D (u j / u k) * (u j / u k) := (div_mul_cancel₀ _ hq).symm
    rw [derivation_val_quotient D (hu.ne j) (hu.ne k), he j, he k, sub_self, zero_mul] at this
    exact hjk this
  show max (pp D w u 0 1) (pp D w u 2 3) <
    Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2
  have hep : max (pp D w u 0 3) (pp D w u 1 3) ≤
      Finset.univ.sup fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2 :=
    max_le
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 3)))
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
  rw [h_linear_rel, dot_product_expand] at hep
  rw [h_upper_unipotent_apply, h_log_sum_two_three]
  exact lt_of_le_of_lt hb (lt_of_lt_of_le (mul_lt_of_lt_one_left hM h2) hep)

def one_condition_def {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (L Θ : Γ) : Prop :=
  w 2 < 1 ∧ approximation_sequence 2 w δ ∧ q_add_mul_structure w δ q ∧ main_arithmetic_geometry_results D w δ q u ∧
  (∀ (σ : Perm (Fin 4)) E, solution_form D w δ q (u ∘ σ) E → valuation_lt_r w (u ∘ σ) E ≤ w 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u) ∧
  bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ∧ w (lam D (sorted_index_map w u)) = L ∧ L ≠ 0 ∧ valuation_int_part L = 0 ∧
  bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u = Θ ^ 28 * L ^ 98 ∧ Θ ≠ 0 ∧ valuation_int_part Θ = 0 ∧ Θ < 1

theorem no_strictly_smaller_component_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ) (d : Fin 4)
    (h : ∀ b, b ≠ d → w (u b) < norm_sup w u) : False := by
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hN : norm_sup w u = w (u m) := hm
  have valuation_bound_submodule_2 : norm_sup w u ≠ 0 := by rw [hN]; exact (Valuation.ne_zero_iff w).2 (hu.ne m)
  have hd : w (u d) < norm_sup w u := by
    have hs := Finset.add_sum_erase Finset.univ u (Finset.mem_univ d)
    rw [hu.eq] at hs
    have he : u d = -∑ b ∈ Finset.univ.erase d, u b := eq_neg_of_add_eq_zero_left hs
    rw [he, Valuation.map_neg]
    exact Valuation.map_sum_lt w valuation_bound_submodule_2 fun b hb => h b (Finset.ne_of_mem_erase hb)
  by_cases h_half_dim : m = d
  · subst h_half_dim
    rw [hN] at hd
    exact lt_irrefl _ hd
  · have hm' := h m h_half_dim
    rw [hN] at hm'
    exact lt_irrefl _ hm'

theorem pair_below_min_valuation {F : Type} [Field F] (w : Valuation F Γ) {v : Fin 4 → F}
    (boolean_component_weight : v 0 ≠ 0) (h : min_pair_ratio w v < 1) :
    (w (v 0) < norm_sup w v ∧ w (v 1) < norm_sup w v) ∨ (w (v 2) < norm_sup w v ∧ w (v 3) < norm_sup w v) := by
  have hN : 0 < norm_sup w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 boolean_component_weight)
    (one_d_propagation.valuation_entry_le_max w v 0)
  unfold min_pair_ratio at h
  rw [div_lt_one₀ hN, min_lt_iff, max_lt_iff, max_lt_iff] at h
  exact h

theorem valuation_dichotomy_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {v : Fin 4 → F} (boolean_component_weight : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v) (w : Valuation F Γ)
    (hT : ¬ witt_congruence_pair D w v → min_pair_ratio w v < 1) :
    min_pair_ratio w v < 1 ∨ ∀ a, w (v a) = norm_sup w v := by
  by_cases hn : witt_congruence_pair D w v
  · obtain ⟨-, h1, h3⟩ := hn
    have h_upper_unipotent_apply : w (v 0) = w (v 1) := by
      by_contra kernel_nonzero_3
      rw [Valuation.map_add_of_distinct_val w kernel_nonzero_3] at h1
      exact absurd h1 (not_lt.2 (le_max_right _ _))
    have hs : v 2 + v 3 = -(v 0 + v 1) := by
      have := boolean_component_weight.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    have h_g3_fixed : w (v 2 + v 3) < w (v 3) := by rw [hs, Valuation.map_neg]; exact h3
    have h_log_sum_two_three : w (v 2) = w (v 3) := by
      by_contra kernel_nonzero_3
      rw [Valuation.map_add_of_distinct_val w kernel_nonzero_3] at h_g3_fixed
      exact absurd h_g3_fixed (not_lt.2 (le_max_right _ _))
    have hN : 0 < norm_sup w v := lt_of_lt_of_le ((Valuation.pos_iff w).2 (boolean_component_weight.ne 0))
      (one_d_propagation.valuation_entry_le_max w v 0)
    by_cases hb : w (v 1) = norm_sup w v ∧ w (v 3) = norm_sup w v
    · right
      intro a
      fin_cases a
      · exact h_upper_unipotent_apply.trans hb.1
      · exact hb.1
      · exact h_log_sum_two_three.trans hb.2
      · exact hb.2
    · left
      unfold min_pair_ratio
      rw [div_lt_one₀ hN, h_upper_unipotent_apply, h_log_sum_two_three, max_self, max_self, min_lt_iff]
      rcases not_and_or.1 hb with h | h
      · exact Or.inl (lt_of_le_of_ne (one_d_propagation.valuation_entry_le_max w v 1) h)
      · exact Or.inr (lt_of_le_of_ne (one_d_propagation.valuation_entry_le_max w v 3) h)
  · exact Or.inl (hT hn)

theorem pp_triangle_inequality_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = norm_sup w u) (a b c : Fin 4) :
    pp D w u a c ≤ max (pp D w u a b) (pp D w u b c) := by
  unfold pp
  rw [one_d_propagation.derivation_valuation_div_chain D (hu a) (hu b) (hu c)]
  simp only [Valuation.map_mul, Valuation.map_pow, hN]
  rcases le_total (w (derivative_ratio_valuation_dichotomy_main D (u a / u b))) (w (derivative_ratio_valuation_dichotomy_main D (u b / u c))) with h | h
  · refine le_trans ?_ (le_max_right _ _)
    have : w (derivative_ratio_valuation_dichotomy_main D (u a / u b) + derivative_ratio_valuation_dichotomy_main D (u b / u c)) ≤ w (derivative_ratio_valuation_dichotomy_main D (u b / u c)) :=
      (Valuation.map_add _ _ _).trans (max_le h le_rfl)
    gcongr
    exact zero_le
  · refine le_trans ?_ (le_max_left _ _)
    have : w (derivative_ratio_valuation_dichotomy_main D (u a / u b) + derivative_ratio_valuation_dichotomy_main D (u b / u c)) ≤ w (derivative_ratio_valuation_dichotomy_main D (u a / u b)) :=
      (Valuation.map_add _ _ _).trans (max_le le_rfl h)
    gcongr
    exact zero_le

theorem all_pairwise_lt_threshold_contradiction {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = norm_sup w u)
    (h1 : pp D w u 0 1 < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) (h2 : pp D w u 0 2 < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u)
    (h3 : pp D w u 0 3 < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) : False := by
  have h0 : ∀ a, pp D w u 0 a < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
    have h_val_bound_25 : pp D w u 0 0 < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
      rw [one_d_propagation.pp_diag_zero_valuation_injectivity_and_permutation_symmetry D w hu]; exact lt_of_le_of_lt zero_le h1
    intro a
    fin_cases a
    exacts [h_val_bound_25, h1, h2, h3]
  have hlt : ∀ a b, pp D w u a b < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := fun a b =>
    lt_of_le_of_lt (pp_triangle_inequality_valuation_map_and_derivation_transfer D w hu hN a 0 b)
      (max_lt (by rw [one_d_propagation.pp_symmetry_valuation_injectivity_and_permutation_symmetry D w hu]; exact h0 a) (h0 b))
  have hpos : ⊥ < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := lt_of_le_of_lt bot_le h1
  have hs : bounded_height_framework.valuation_dichotomy_main.pair_sup D w u < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u :=
    (Finset.sup_lt_iff (s := Finset.univ) hpos).2 fun (c : Fin 4 × Fin 4) _ => hlt c.1 c.2
  exact lt_irrefl _ hs

theorem two_shifted_below_threshold_contradiction {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (hN : ∀ a, w (u a) = norm_sup w u) {i j : Fin 3} (hij : i ≠ j)
    (hi : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop i u) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u)
    (hj : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop j u) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) : False := by
  have hT : ∀ a b c, pp D w u a b < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u → pp D w u b c < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u →
      pp D w u a c < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := fun a b c h h' =>
    lt_of_le_of_lt (pp_triangle_inequality_valuation_map_and_derivation_transfer D w hu hN a b c) (max_lt h h')
  have hS : ∀ a b, pp D w u a b < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u → pp D w u b a < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u :=
    fun a b h => by rw [one_d_propagation.pp_symmetry_valuation_injectivity_and_permutation_symmetry D w hu]; exact h
  fin_cases i <;> fin_cases j <;>
    simp [bounded_height_framework.valuation_dichotomy_main.cross_pair_norm, good_tuple_drop, one_d_propagation.pp_permutation_reindex, swap_apply_def] at hi hj hij
  · exact all_pairwise_lt_threshold_contradiction D w hu hN hi.1 hj.1 (hT 0 2 3 hj.1 hi.2)
  · exact all_pairwise_lt_threshold_contradiction D w hu hN hi.1 (hT 0 3 2 hj.1 (hS 2 3 hi.2)) hj.1
  · exact all_pairwise_lt_threshold_contradiction D w hu hN hj.1 hi.1 (hT 0 2 3 hi.1 hj.2)
  · exact all_pairwise_lt_threshold_contradiction D w hu hN (hT 0 2 1 hi.1 hj.2) hi.1 hj.1
  · exact all_pairwise_lt_threshold_contradiction D w hu hN hj.1 (hT 0 3 2 hi.1 (hS 2 3 hj.2)) hi.1
  · exact all_pairwise_lt_threshold_contradiction D w hu hN (hT 0 2 1 hj.1 hi.2) hj.1 hi.1

theorem two_small_valuations_contradiction {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ) {i j : Fin 3}
    (hij : i ≠ j) (hi : min_pair_ratio w (good_tuple_drop i u) < 1) (hj : min_pair_ratio w (good_tuple_drop j u) < 1) : False := by
  have hi' := pair_below_min_valuation w ((one_d_propagation.nonarchimedean_4perm_invariance_v2 hu (swap 1 i.succ)).ne 0) hi
  have hj' := pair_below_min_valuation w ((one_d_propagation.nonarchimedean_4perm_invariance_v2 hu (swap 1 j.succ)).ne 0) hj
  have key := no_strictly_smaller_component_valuation_map_and_derivation_transfer hu w
  rw [one_d_propagation.valuation_4perm_symmetry] at hi' hj'
  fin_cases i <;> fin_cases j <;> simp [swap_apply_def] at hi' hj' hij <;>
    rcases hi' with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hj' with ⟨c, d⟩ | ⟨c, d⟩ <;>
    first
    | (refine key 0 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 1 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 2 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)
    | (refine key 3 fun x hx => ?_; fin_cases x <;> first | exact (hx rfl).elim | assumption)

theorem unique_shifted_below_threshold : bounded_by_power_set → type_c fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → approximation_sequence 2 w δ → q_add_mul_structure w δ q → main_arithmetic_geometry_results D w δ q u → ∀ i j : Fin 3,
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop i u) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u →
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop j u) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u → i = j := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 hA hF hL i j hi hj
  by_contra hij
  have hR : ∀ σ : Perm (Fin 4), bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ (u ∘ σ) = bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 hA hF).2.1
  have key : ∀ k : Fin 3, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop k u) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u →
      min_pair_ratio w (good_tuple_drop k u) < 1 ∨ ∀ a, w (u a) = norm_sup w u := by
    intro k hk
    have hs : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (good_tuple_drop k u) := one_d_propagation.nonarchimedean_4perm_invariance_v2 hu (swap 1 k.succ)
    have hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D w (good_tuple_drop k u) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w u :=
      one_d_propagation.perm_invariance_valuation_injectivity_and_permutation_symmetry D w u _
    have ht := hG.1.2.2.2.2.2 K F D (good_tuple_drop k u) hs w δ q h2 hA hF
      (one_d_propagation.relation_4perm_invariance hR hL (swap 1 k.succ)) (by rw [hep]; exact hk)
    rcases valuation_dichotomy_valuation_map_and_derivation_transfer hs w (fun hn => (ht.2.1 hn).1) with h | h
    · exact Or.inl h
    · refine Or.inr fun a => ?_
      have e := h (swap 1 k.succ a)
      rw [show norm_sup w (good_tuple_drop k u) = norm_sup w u from one_d_propagation.valuation_4perm_symmetry w u _] at e
      simpa only [good_tuple_drop, Function.comp_apply, swap_apply_self] using e
  rcases key i hi with hsi | h_norm_bound_6
  · rcases key j hj with hsj | h_witness_14
    · exact two_small_valuations_contradiction hu w hij hsi hsj
    · exact two_shifted_below_threshold_contradiction D w hu.ne h_witness_14 hij hi hj
  · exact two_shifted_below_threshold_contradiction D w hu.ne h_norm_bound_6 hij hi hj

theorem shift_zero_is_identity_valuation_map_and_derivation_transfer {F : Type} (u : Fin 4 → F) : good_tuple_drop 0 u = u := by
  funext i
  simp [good_tuple_drop]

theorem pp_order_preserved_under_direction {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4 × Fin 4)
    (h : bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u a.1 a.2 < bounded_height_framework.valuation_dichotomy_main.pp D S.base_valuation u b.1 b.2) :
    bounded_height_framework.valuation_dichotomy_main.pp D (S.w d) u a.1 a.2 < bounded_height_framework.valuation_dichotomy_main.pp D (S.w d) u b.1 b.2 := by
  have key : ∀ v : Valuation F Γ, bounded_height_framework.valuation_dichotomy_main.pp D v u a.1 a.2 < bounded_height_framework.valuation_dichotomy_main.pp D v u b.1 b.2 ↔
      v (u a.1 * u a.2 * derivative_ratio_valuation_dichotomy_main D (u a.1 / u a.2) ^ 7) <
        v (u b.1 * u b.2 * derivative_ratio_valuation_dichotomy_main D (u b.1 / u b.2) ^ 7) := by
    intro v
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    have h0 : 0 < norm_sup v u :=
      lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu 0))
        (Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ 0))
    exact div_lt_div_iff_of_pos_right (pow_pos h0 2)
  rw [key] at h ⊢
  exact one_d_propagation.dir_weight_strict_monotone S d h

theorem proximity_order_preserved_under_direction {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) (h : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D S.base_valuation (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D S.base_valuation u) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (S.w d) (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D (S.w d) u := by
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm bounded_height_framework.valuation_dichotomy_main.pair_sup at h ⊢
  rw [edge_propagation_one_symmetric.pp_permutation_equivariance_permutation_invariance_and_valuation_equivalence, edge_propagation_one_symmetric.pp_permutation_equivariance_permutation_invariance_and_valuation_equivalence] at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (pp_order_preserved_under_direction S d hu (σ 0, σ 1) c hc.1)
    (pp_order_preserved_under_direction S d hu (σ 2, σ 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ c))

theorem proximity_below_threshold_from_small_valuation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (w : Valuation F Γ) (h2 : w 2 < 1) (hs : min_pair_ratio w u ≤ w 2) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
  have h0 : 0 < norm_sup w u :=
    lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hu.ne 0))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
  unfold min_pair_ratio at hs
  rw [div_le_iff₀ h0] at hs
  rcases min_le_iff.mp hs with h | h
  · exact valuation_strict_inequality_under_bound hu w h2 h
  · have hA : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (swap_last_two u) := by
      rw [one_d_propagation.is_swap_composition_valuation_injectivity_and_permutation_symmetry]
      exact one_d_propagation.nonarchimedean_4perm_invariance hu _
    have hm : max (w (swap_last_two u 0)) (w (swap_last_two u 1)) ≤ w 2 * norm_sup w (swap_last_two u) := by
      rw [one_d_propagation.max_valuation_swap_invariant]
      exact h
    have := valuation_strict_inequality_under_bound hA w h2 hm
    rwa [one_d_propagation.invariance_valuation_injectivity_and_permutation_symmetry_2, one_d_propagation.is_swap_composition_valuation_injectivity_and_permutation_symmetry,
      one_d_propagation.perm_invariance_valuation_injectivity_and_permutation_symmetry] at this

theorem proximity_holds_for_all_directions (hG : bounded_by_power_set) (hQ : valuation_bound_property_valuation_dichotomy_main) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (h_extra_12 : valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B : Set F} (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (y : C.V) (d0 : (C.S y).Dir)
    (h0 : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S y).w d0) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S y).w d0) u) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S y).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S y).base_valuation u ∧
      ∀ d, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S y).w d) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S y).w d) u := by
  obtain ⟨q0, zero_character_bounded_denominator⟩ := (one_d_propagation.derivation_valuation_power_bound_valuation_injectivity_and_permutation_symmetry hG hQ K F D u hu h_extra_12 B hB C y).1
  have ideal_restriction_norm_bound := ((one_d_propagation.derivation_valuation_power_bound_valuation_injectivity_and_permutation_symmetry hG hQ K F D u hu h_extra_12 B hB C y).2 q0 zero_character_bounded_denominator).1
  obtain ⟨t, ht, -⟩ := C.set_deriv_val_cond y
  have homogeneous_lift_valuation_coefficient_matrix_encoding : Flat u (C.S y) := ((hQ K F D u hu h_extra_12 B hB C).1.2 y).1
  have hz : exists_small_pair D (C.S y).base_valuation u := by
    by_contra hn
    have cubic_diophantine_bound_for_helper_fn : ∀ d, ¬ exists_small_pair D ((C.S y).w d) u := by
      by_cases hO : all_sums_small (C.S y).base_valuation u
      · exact (hG.2.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ zero_character_bounded_denominator (C.frob y) ideal_restriction_norm_bound hn
          hO).2 homogeneous_lift_valuation_coefficient_matrix_encoding
      · exact ((hG.2.2.1 K F D u hu (C.S y) q0 (C.q y) ⟨t, ht⟩ zero_character_bounded_denominator (C.frob y) ideal_restriction_norm_bound hn
          hO).2 homogeneous_lift_valuation_coefficient_matrix_encoding).1
    exact cubic_diophantine_bound_for_helper_fn d0 ⟨0, by rw [shift_zero_is_identity_valuation_map_and_derivation_transfer]; exact h0⟩
  obtain ⟨j, hj⟩ := hz
  have h_j_def := proximity_order_preserved_under_direction (C.S y) d0 hu.ne (swap 1 j.succ) hj
  have aeval_homogeneous_scaling_span_integrality_transcendence := one_d_propagation.derivation_weight_of_two_lt_one (C.S y) d0
  have dir_transfer := (one_d_propagation.bound_under_permutation hG hQ K F D u hu h_extra_12 B hB C y d0).1
  have hj0 : j = 0 := unique_shifted_below_threshold hG K F D u hu ((C.S y).w d0) ((C.S y).δ d0) (C.q y d0) aeval_homogeneous_scaling_span_integrality_transcendence
    ((C.S y).ap d0) (C.frob y d0) dir_transfer j 0 h_j_def (by rw [shift_zero_is_identity_valuation_map_and_derivation_transfer]; exact h0)
  subst hj0
  rw [shift_zero_is_identity_valuation_map_and_derivation_transfer] at hj
  refine ⟨hj, fun d => ?_⟩
  have := proximity_order_preserved_under_direction (C.S y) d hu.ne 1 (by simpa using hj)
  simpa using this

theorem proximity_propagates_along_edge {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0) {B : Set F} (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u)
    {y y' : C.V} {d : (C.S y).Dir} {d' : (C.S y').Dir} (hE : C.Edge ⟨y, d⟩ ⟨y', d'⟩)
    (h : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S y).w d) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S y).w d) u) :
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S y').w d') u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S y').w d') u := by
  obtain ⟨-, -, len, -, h_one_le_t_pow⟩ := C.edge _ _ hE
  have hT : valuation_pair_shift_condition ((C.S y).w d) ((C.S y').w d')
      (permuted_extended_span_set D ((C.S y).δ d) (C.q y d) u) len := h_one_le_t_pow
  unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm bounded_height_framework.valuation_dichotomy_main.pair_sup at h ⊢
  obtain ⟨c, -, hc⟩ := Finset.lt_sup_iff.mp h
  rw [max_lt_iff] at hc
  exact lt_of_lt_of_le (max_lt (edge_propagation_one_symmetric.pp_order_preserved_under_equivalence hT hu (0, 1) c hc.1)
    (edge_propagation_one_symmetric.pp_order_preserved_under_equivalence hT hu (2, 3) c hc.2))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D ((C.S y').w d') u c.1 c.2)
      (Finset.mem_univ c))

theorem proximity_holds_all_directions_from_existence : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, min_pair_ratio ((C.S x).w d) u ≤ (C.S x).w d 2) → ∀ y,
      bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S y).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S y).base_valuation u ∧
      ∀ d, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S y).w d) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C hx y
  obtain ⟨x, d, hxd⟩ := hx
  have reduce_polynomial_identity_to_S : ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S a).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S a).base_valuation u ∧
        ∀ e, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S a).w e) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S a).w e) u) →
      (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S b).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S b).base_valuation u ∧
        ∀ e, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S b).w e) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact proximity_holds_for_all_directions hG hQ sub_equiv_inductive_4 h_extra_12 hB C b e' (proximity_propagates_along_edge sub_equiv_inductive_4.ne C hE (ha.2 e))
  have h_smul_in_poly : ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S a).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S a).base_valuation u ∧
        ∀ e, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S a).w e) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S a).w e) u) →
      (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S b).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S b).base_valuation u ∧
        ∀ e, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S b).w e) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact reduce_polynomial_identity_to_S _ _ hbc ih
  have h_rk_apply : ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx := proximity_holds_for_all_directions hG hQ sub_equiv_inductive_4 h_extra_12 hB C x d
    (proximity_below_threshold_from_small_valuation sub_equiv_inductive_4 _ (one_d_propagation.derivation_weight_of_two_lt_one (C.S x) d) hxd)
  have h_t_3 := h_smul_in_poly x C.root (h_rk_apply x (C.conn x)) hPx
  exact h_smul_in_poly C.root y (C.conn y) h_t_3

theorem multiplicative_valuation_map_and_derivation_transfer_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g * h) = derivative_ratio_valuation_dichotomy_main D g + derivative_ratio_valuation_dichotomy_main D h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz]
  field_simp
  simp only [smul_eq_mul]
  ring

theorem quotient_rule_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g / h) = derivative_ratio_valuation_dichotomy_main D g - derivative_ratio_valuation_dichotomy_main D h := by
  have h1 : derivative_ratio_valuation_dichotomy_main D (g / h * h) = derivative_ratio_valuation_dichotomy_main D (g / h) + derivative_ratio_valuation_dichotomy_main D h :=
    multiplicative_valuation_map_and_derivation_transfer_2 D (div_ne_zero hg hh) hh
  rw [div_mul_cancel₀ g hh] at h1
  rw [h1]; ring

theorem reciprocal_valuation_equal {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (derivative_ratio_valuation_dichotomy_main D (g / h)) = w (derivative_ratio_valuation_dichotomy_main D (h / g)) := by
  rw [quotient_rule_valuation_map_and_derivation_transfer D hg hh, quotient_rule_valuation_map_and_derivation_transfer D hh hg, ← Valuation.map_neg, neg_sub]

theorem triangle_inequality_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) : w (derivative_ratio_valuation_dichotomy_main D (a / c)) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (a / b))) (w (derivative_ratio_valuation_dichotomy_main D (b / c))) := by
  have e : derivative_ratio_valuation_dichotomy_main D (a / c) = derivative_ratio_valuation_dichotomy_main D (a / b) + derivative_ratio_valuation_dichotomy_main D (b / c) := by
    rw [quotient_rule_valuation_map_and_derivation_transfer D ha hc, quotient_rule_valuation_map_and_derivation_transfer D ha hb, quotient_rule_valuation_map_and_derivation_transfer D hb hc]; ring
  rw [e]
  exact Valuation.map_add _ _ _

theorem mul_le_mul_left_cancel_valuation_map_and_derivation_transfer {a b c : Γ} (hc : c ≠ 0) (h : c * a ≤ c * b) : a ≤ b := by
  have h' : c⁻¹ * (c * a) ≤ c⁻¹ * (c * b) := by gcongr
  rwa [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at h'

theorem mul_lt_mul_left_of_pos_valuation_map_and_derivation_transfer {a b c : Γ} (hc : c ≠ 0) (h : a < b) : c * a < c * b :=
  lt_of_le_of_ne (by gcongr) fun e =>
    h.ne (mul_le_mul_left_cancel_valuation_map_and_derivation_transfer hc e.le |>.antisymm (mul_le_mul_left_cancel_valuation_map_and_derivation_transfer hc e.ge))

theorem pow_lt_pow_succ_of_lt {a b : Γ} (h : a < b) (n : ℕ) : a ^ (n + 1) < b ^ (n + 1) := by
  have hb : b ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  induction n with
  | zero => simpa using h
  | succ n ih =>
    calc a ^ (n + 1 + 1) = a ^ (n + 1) * a := pow_succ _ _
      _ ≤ b ^ (n + 1) * a := by gcongr
      _ < b ^ (n + 1) * b := mul_lt_mul_left_of_pos_valuation_map_and_derivation_transfer (pow_ne_zero _ hb) h
      _ = b ^ (n + 1 + 1) := (pow_succ _ _).symm

theorem le_of_pow_seven_le {a b : Γ} (h : a ^ 7 ≤ b ^ 7) : a ≤ b :=
  not_lt.1 fun hc => not_le.2 (pow_lt_pow_succ_of_lt hc 6) h

theorem pp_symm_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : bounded_height_framework.valuation_dichotomy_main.pp D w u i j = bounded_height_framework.valuation_dichotomy_main.pp D w u j i := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  simp only [Valuation.map_mul, Valuation.map_pow, reciprocal_valuation_equal D w (hu i) (hu j)]
  rw [mul_comm (w (u i)) (w (u j))]

theorem pp_diag_zero_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    (i : Fin 4) : bounded_height_framework.valuation_dichotomy_main.pp D w u i i = 0 := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp derivative_ratio_valuation_dichotomy_main
  rw [div_self (hu i), Derivation.map_one_eq_zero]
  simp

theorem pp_within_block_bounded {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    {i j : Fin 4} (h : ((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1)) ∨ ((i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3))) :
    bounded_height_framework.valuation_dichotomy_main.pp D w u i j ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
  rcases h with ⟨hi | hi, hj | hj⟩ | ⟨hi | hi, hj | hj⟩ <;> subst hi hj <;>
    first
    | (rw [pp_diag_zero_valuation_map_and_derivation_transfer D w hu]; exact zero_le)
    | exact le_max_left _ _
    | exact le_max_right _ _
    | (rw [pp_symm_valuation_map_and_derivation_transfer D w hu]; exact le_max_left _ _)
    | (rw [pp_symm_valuation_map_and_derivation_transfer D w hu]; exact le_max_right _ _)

theorem pp_monotone_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {i k i' k' : Fin 4}
    (hi : w (u i) ≤ w (u i')) (hk : w (u k) ≤ w (u k'))
    (ho : w (derivative_ratio_valuation_dichotomy_main D (u i / u k)) ≤ w (derivative_ratio_valuation_dichotomy_main D (u i' / u k'))) :
    bounded_height_framework.valuation_dichotomy_main.pp D w u i k ≤ bounded_height_framework.valuation_dichotomy_main.pp D w u i' k' := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  apply div_le_div_of_nonneg_right ?_ zero_le
  gcongr

theorem pp_cross_block_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {i j k : Fin 4}
    (h : w (derivative_ratio_valuation_dichotomy_main D (u i / u k)) ≤ w (derivative_ratio_valuation_dichotomy_main D (u i / u j))) :
    bounded_height_framework.valuation_dichotomy_main.pp D w u i k * w (u j) ≤ norm_sup w u * bounded_height_framework.valuation_dichotomy_main.pp D w u i j := by
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  simp only [Valuation.map_mul, Valuation.map_pow]
  rw [div_mul_eq_mul_div, mul_div_assoc']
  apply div_le_div_of_nonneg_right ?_ zero_le
  have hk : w (u k) ≤ norm_sup w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  calc w (u i) * w (u k) * w (derivative_ratio_valuation_dichotomy_main D (u i / u k)) ^ 7 * w (u j)
      = w (u k) * (w (u i) * w (u j) * w (derivative_ratio_valuation_dichotomy_main D (u i / u k)) ^ 7) := by ac_rfl
    _ ≤ norm_sup w u * (w (u i) * w (u j) * w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7) := by gcongr

theorem lt_of_mul_le_and_bounds {x p e s M a : Γ} (h1 : x * a ≤ M * p) (h2 : p < s ^ 2 * e)
    (h3 : s * M ≤ a) (h4 : s ≤ 1) (ha : a ≠ 0) : x < e := by
  by_contra hx
  push Not at hx
  have he : e ≠ 0 := by
    rintro rfl
    rw [mul_zero] at h2
    exact not_lt.2 zero_le h2
  have hae : a * e ≤ M * p := by
    rw [mul_comm a e]
    exact (by gcongr : e * a ≤ x * a).trans h1
  have hM : M ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hae
    exact mul_ne_zero ha he (le_antisymm hae zero_le)
  have key : M * (s ^ 2 * e) ≤ M * p :=
    calc M * (s ^ 2 * e) = (s * M) * (s * e) := by rw [pow_two]; ac_rfl
      _ ≤ a * (1 * e) := by gcongr
      _ ≤ M * p := by rw [one_mul]; exact hae
  exact not_le.2 h2 (mul_le_mul_left_cancel_valuation_map_and_derivation_transfer hM key)

theorem pp_dichotomy {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (hu : ∀ i, u i ≠ 0)
    {i i0 k drop_first_var_aeval : Fin 4} {s : Γ}
    (hpi : bounded_height_framework.valuation_dichotomy_main.pp D w u i i0 < s ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u)
    (hpk : bounded_height_framework.valuation_dichotomy_main.pp D w u k drop_first_var_aeval < s ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u)
    (hia : w (u i) ≤ w (u i0)) (diophantine_approximation_property_holds_integral_extension_auto : w (u k) ≤ w (u drop_first_var_aeval))
    (hsa : s * norm_sup w u ≤ w (u i0)) (quadratic_form_bound_by_rank : s * norm_sup w u ≤ w (u drop_first_var_aeval)) (hs1 : s ≤ 1) :
    bounded_height_framework.valuation_dichotomy_main.pp D w u i k < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ∨
      bounded_height_framework.valuation_dichotomy_main.pp D w u i k ≤ bounded_height_framework.valuation_dichotomy_main.pp D w u i0 drop_first_var_aeval := by
  have t1 := triangle_inequality_valuation_map_and_derivation_transfer D w (hu i) (hu i0) (hu k)
  have t2 := triangle_inequality_valuation_map_and_derivation_transfer D w (hu i0) (hu drop_first_var_aeval) (hu k)
  rcases le_max_iff.1 t1 with h1 | h1
  · exact Or.inl (lt_of_mul_le_and_bounds (pp_cross_block_bound D w u h1) hpi hsa hs1
      ((Valuation.ne_zero_iff w).2 (hu i0)))
  · rcases le_max_iff.1 (h1.trans t2) with h2 | h2
    · exact Or.inr (pp_monotone_valuation_map_and_derivation_transfer D w u hia diophantine_approximation_property_holds_integral_extension_auto h2)
    · left
      rw [pp_symm_valuation_map_and_derivation_transfer D w hu i k]
      have h3 : w (derivative_ratio_valuation_dichotomy_main D (u k / u i)) ≤ w (derivative_ratio_valuation_dichotomy_main D (u k / u drop_first_var_aeval)) := by
        rw [reciprocal_valuation_equal D w (hu k) (hu i), reciprocal_valuation_equal D w (hu k) (hu drop_first_var_aeval)]
        exact h2
      exact lt_of_mul_le_and_bounds (pp_cross_block_bound D w u h3) hpk quadratic_form_bound_by_rank hs1
        ((Valuation.ne_zero_iff w).2 (hu drop_first_var_aeval))

theorem valuation_ratio_bound_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {j ring_int_embedding : Fin 4} {s L : Γ}
    (hj : w (u j) = w (u ring_int_embedding)) (hc : w (u ring_int_embedding) ≠ 0) (hs : s * norm_sup w u ≤ w (u ring_int_embedding)) (hs1 : s ≤ 1)
    (hlt : bounded_height_framework.valuation_dichotomy_main.pp D w u ring_int_embedding j < s ^ 2 * (s * L ^ 7)) : w (derivative_ratio_valuation_dichotomy_main D (u ring_int_embedding / u j)) < L := by
  by_contra hx
  push Not at hx
  have hM : norm_sup w u ≠ 0 := fun h =>
    hc (le_antisymm ((Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ ring_int_embedding)).trans
      h.le) zero_le)
  have hpp : s ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (u ring_int_embedding / u j)) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.pp D w u ring_int_embedding j := by
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hj]
    rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hM))]
    calc s ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (u ring_int_embedding / u j)) ^ 7 * norm_sup w u ^ 2
        = (s * norm_sup w u) * (s * norm_sup w u) * w (derivative_ratio_valuation_dichotomy_main D (u ring_int_embedding / u j)) ^ 7 := by
          rw [pow_two, pow_two]; ac_rfl
      _ ≤ w (u ring_int_embedding) * w (u ring_int_embedding) * w (derivative_ratio_valuation_dichotomy_main D (u ring_int_embedding / u j)) ^ 7 := by gcongr
  have h7 : s ^ 2 * (s * L ^ 7) ≤ s ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (u ring_int_embedding / u j)) ^ 7 := by
    gcongr
    calc s * L ^ 7 ≤ 1 * L ^ 7 := by gcongr
      _ = L ^ 7 := one_mul _
      _ ≤ _ := by gcongr
  exact not_le.2 hlt (h7.trans hpp)

theorem algebraic_identity_ab_L (a b L : Γ) :
    a * b * L ^ 7 / max a b ^ 2 = min a b / max a b * L ^ 7 := by
  rcases eq_or_ne (max a b) 0 with hM | hM
  · rw [hM]; simp
  rw [div_eq_iff (pow_ne_zero 2 hM), ← min_mul_max a b]
  calc min a b * max a b * L ^ 7 = (min a b / max a b * max a b) * (max a b * L ^ 7) := by
        rw [div_mul_cancel₀ _ hM]; ac_rfl
    _ = min a b / max a b * L ^ 7 * max a b ^ 2 := by rw [pow_two]; ac_rfl

theorem exists_max_val_in_first_pair {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ i0 : Fin 4, (i0 = 0 ∨ i0 = 1) ∧ sorted_index_map w u 1 = u i0 ∧ w (u 0) ≤ w (u i0) ∧
      w (u 1) ≤ w (u i0) := by
  by_cases h : w (u 1) < w (u 0)
  · refine ⟨0, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [sorted_index_map, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨1, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [sorted_index_map, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem exists_max_val_in_second_pair {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ drop_first_var_aeval : Fin 4, (drop_first_var_aeval = 2 ∨ drop_first_var_aeval = 3) ∧ sorted_index_map w u 3 = u drop_first_var_aeval ∧ w (u 2) ≤ w (u drop_first_var_aeval) ∧
      w (u 3) ≤ w (u drop_first_var_aeval) := by
  by_cases h : w (u 3) < w (u 2)
  · refine ⟨2, Or.inl rfl, ?_, le_rfl, h.le⟩
    rw [sorted_index_map, if_pos h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]
  · refine ⟨3, Or.inr rfl, ?_, not_lt.1 h, le_rfl⟩
    rw [sorted_index_map, if_neg h]
    split_ifs <;> simp [swap_apply_of_ne_of_ne]

theorem main_valuation_bound_theorem_valuation_map_and_derivation_transfer : bounded_by_power_set → type_c fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F),
    w 2 < 1 → approximation_sequence 2 w δ → q_add_mul_structure w δ q → main_arithmetic_geometry_results D w δ q u →
    bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u →
    w (lam D (sorted_index_map w u)) ≠ 0 ∧
    (∀ i k : Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      w (u 0) ≤ w (u i) → w (u 1) ≤ w (u i) → w (u 2) ≤ w (u k) → w (u 3) ≤ w (u k) →
      w (derivative_ratio_valuation_dichotomy_main D (u i / u k)) = w (lam D (sorted_index_map w u))) ∧
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w u = min_pair_ratio w u * w (lam D (sorted_index_map w u)) ^ 7 ∧
    bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u ≤ min_pair_ratio w u ^ 28 * w (lam D (sorted_index_map w u)) ^ 98 := by
  intro hG K F _ _ _ _ _ D u hu w δ q h2 lt_max_right h_extra_hypothesis_3 h_last_component_3 hnn
  obtain ⟨analytic_approx, iterated_tower_bounds_2, implies_chain_step⟩ := hG.1.2.2.2.2.2 K F D u hu w δ q h2 lt_max_right h_extra_hypothesis_3 h_last_component_3 hnn
  have kernel_nonzero_3 := hu.ne
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hs1, h_poly_coeff_nonneg, hA1⟩ := exists_max_val_in_first_pair w u
  obtain ⟨drop_first_var_aeval, transition_matrix_existence, h_unit_valuation, etale_lifting_3, p_adic_instances⟩ := exists_max_val_in_second_pair w u
  have is_homogeneous : lam D (sorted_index_map w u) = derivative_ratio_valuation_dichotomy_main D (u i0 / u drop_first_var_aeval) := by
    show derivative_ratio_valuation_dichotomy_main D (sorted_index_map w u 1 / sorted_index_map w u 3) = _
    rw [hs1, h_unit_valuation]
  rw [is_homogeneous]
  have ha0 : w (u i0) ≠ 0 := (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 i0)
  have corollary_Q : w (u drop_first_var_aeval) ≠ 0 := (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 drop_first_var_aeval)
  have h_kron_delta_eq : max (w (u 0)) (w (u 1)) = w (u i0) :=
    le_antisymm (max_le h_poly_coeff_nonneg hA1) (by rcases kernel_preservation_bounded_height_polynomials_and_eigenform_exi with h | h <;> rw [h] <;> simp)
  have max_eq_norm_sup : max (w (u 2)) (w (u 3)) = w (u drop_first_var_aeval) :=
    le_antisymm (max_le etale_lifting_3 p_adic_instances) (by rcases transition_matrix_existence with h | h <;> rw [h] <;> simp)
  have hM : norm_sup w u = max (w (u i0)) (w (u drop_first_var_aeval)) := by
    rw [← h_kron_delta_eq, ← max_eq_norm_sup]
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp
    · have h : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
        Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
      exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))
  have m_admissibility : norm_sup w u ≠ 0 := by
    rw [hM]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha0) (le_max_left _ _))
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u = min (w (u i0)) (w (u drop_first_var_aeval)) / norm_sup w u := by
    unfold min_pair_ratio; rw [h_kron_delta_eq, max_eq_norm_sup]
  have h_optimal_center : min (w (u i0)) (w (u drop_first_var_aeval)) ≠ 0 := by
    rcases min_choice (w (u i0)) (w (u drop_first_var_aeval)) with h | h <;> rw [h] <;> assumption
  have hsa : min_pair_ratio w u * norm_sup w u ≤ w (u i0) := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, div_mul_cancel₀ _ m_admissibility]; exact min_le_left _ _
  have quadratic_form_bound_by_rank : min_pair_ratio w u * norm_sup w u ≤ w (u drop_first_var_aeval) := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, div_mul_cancel₀ _ m_admissibility]; exact min_le_right _ _
  have group_action_jet_smoothness : min_pair_ratio w u ≤ 1 := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, div_le_iff₀ (zero_lt_iff.2 m_admissibility), one_mul, hM]; exact min_le_max
  have hsne : min_pair_ratio w u ≠ 0 := by rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; exact div_ne_zero h_optimal_center m_admissibility
  have h_weight_cond_2 : ∀ i k, w (u i) = w (u i0) → w (u k) = w (u drop_first_var_aeval) →
      bounded_height_framework.valuation_dichotomy_main.pp D w u i k = min_pair_ratio w u * w (derivative_ratio_valuation_dichotomy_main D (u i / u k)) ^ 7 := by
    intro i k hi hk
    unfold bounded_height_framework.valuation_dichotomy_main.pp
    simp only [Valuation.map_mul, Valuation.map_pow, hi, hk]
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hM]
    exact algebraic_identity_ab_L _ _ _
  have h_not_in_ideal : ∀ i, (i = 0 ∨ i = 1) → w (u i) ≤ w (u i0) := by
    rintro i (h | h) <;> rw [h] <;> assumption
  have h_zero_ne_k : ∀ k, (k = 2 ∨ k = 3) → w (u k) ≤ w (u drop_first_var_aeval) := by
    rintro k (h | h) <;> rw [h] <;> assumption
  have h_basis_ext : ∀ i k, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      bounded_height_framework.valuation_dichotomy_main.pp D w u i k < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ∨
        bounded_height_framework.valuation_dichotomy_main.pp D w u i k ≤ bounded_height_framework.valuation_dichotomy_main.pp D w u i0 drop_first_var_aeval := fun i k hi hk =>
    pp_dichotomy D w kernel_nonzero_3
      (lt_of_le_of_lt (pp_within_block_bounded D w kernel_nonzero_3 (Or.inl ⟨hi, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩)) analytic_approx)
      (lt_of_le_of_lt (pp_within_block_bounded D w kernel_nonzero_3 (Or.inr ⟨hk, transition_matrix_existence⟩)) analytic_approx)
      (h_not_in_ideal i hi) (h_zero_ne_k k hk) hsa quadratic_form_bound_by_rank group_action_jet_smoothness
  have h_lift_preserves_pair : ∀ j : Fin 4, (j = 0 ∨ j = 1) ∨ (j = 2 ∨ j = 3) := by decide
  have cubic_diophantine_bound_for_helper_fn : ∀ c : Fin 4 × Fin 4, bounded_height_framework.valuation_dichotomy_main.pp D w u c.1 c.2 < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ∨
      bounded_height_framework.valuation_dichotomy_main.pp D w u c.1 c.2 ≤ bounded_height_framework.valuation_dichotomy_main.pp D w u i0 drop_first_var_aeval := by
    rintro ⟨i, k⟩
    rcases h_lift_preserves_pair i with hi | hi <;> rcases h_lift_preserves_pair k with hk | hk
    · exact Or.inl (lt_of_le_of_lt (pp_within_block_bounded D w kernel_nonzero_3 (Or.inl ⟨hi, hk⟩)) hnn)
    · exact h_basis_ext i k hi hk
    · rw [pp_symm_valuation_map_and_derivation_transfer D w kernel_nonzero_3]; exact h_basis_ext k i hk hi
    · exact Or.inl (lt_of_le_of_lt (pp_within_block_bounded D w kernel_nonzero_3 (Or.inr ⟨hi, hk⟩)) hnn)
  have hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D w u = bounded_height_framework.valuation_dichotomy_main.pp D w u i0 drop_first_var_aeval := by
    apply le_antisymm
    · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w u c.1 c.2)
      have hc' : bounded_height_framework.valuation_dichotomy_main.pair_sup D w u = bounded_height_framework.valuation_dichotomy_main.pp D w u c.1 c.2 := hc
      rcases cubic_diophantine_bound_for_helper_fn c with h | h
      · rw [hc'] at h; exact absurd h (lt_irrefl _)
      · rw [hc']; exact h
    · exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w u c.1 c.2)
        (Finset.mem_univ (i0, drop_first_var_aeval))
  have h_valuation : bounded_height_framework.valuation_dichotomy_main.pair_sup D w u = min_pair_ratio w u * w (derivative_ratio_valuation_dichotomy_main D (u i0 / u drop_first_var_aeval)) ^ 7 := by
    rw [hep]; exact h_weight_cond_2 i0 drop_first_var_aeval rfl rfl
  have hL : w (derivative_ratio_valuation_dichotomy_main D (u i0 / u drop_first_var_aeval)) ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num), mul_zero] at h_valuation
    rw [h_valuation] at hnn
    exact not_lt.2 zero_le hnn
  refine ⟨hL, ?_, h_valuation, ?_⟩
  · intro i k hi hk h0 h1 h2' h_g3_fixed
    have hia : w (u i) = w (u i0) :=
      le_antisymm (h_not_in_ideal i hi) (by rcases kernel_preservation_bounded_height_polynomials_and_eigenform_exi with h | h <;> rw [h] <;> assumption)
    have diophantine_approximation_property_holds_integral_extension_auto : w (u k) = w (u drop_first_var_aeval) :=
      le_antisymm (h_zero_ne_k k hk) (by rcases transition_matrix_existence with h | h <;> rw [h] <;> assumption)
    apply le_antisymm
    · apply le_of_pow_seven_le
      apply mul_le_mul_left_cancel_valuation_map_and_derivation_transfer hsne
      rw [← h_weight_cond_2 i k hia diophantine_approximation_property_holds_integral_extension_auto, ← h_valuation]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => bounded_height_framework.valuation_dichotomy_main.pp D w u c.1 c.2)
        (Finset.mem_univ (i, k))
    · have hx : w (derivative_ratio_valuation_dichotomy_main D (u i0 / u i)) < w (derivative_ratio_valuation_dichotomy_main D (u i0 / u drop_first_var_aeval)) := by
        apply valuation_ratio_bound_valuation_map_and_derivation_transfer D w u hia ha0 hsa group_action_jet_smoothness
        rw [← h_valuation]
        exact lt_of_le_of_lt (pp_within_block_bounded D w kernel_nonzero_3 (Or.inl ⟨kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hi⟩)) analytic_approx
      have hy : w (derivative_ratio_valuation_dichotomy_main D (u drop_first_var_aeval / u k)) < w (derivative_ratio_valuation_dichotomy_main D (u i0 / u drop_first_var_aeval)) := by
        apply valuation_ratio_bound_valuation_map_and_derivation_transfer D w u diophantine_approximation_property_holds_integral_extension_auto corollary_Q quadratic_form_bound_by_rank group_action_jet_smoothness
        rw [← h_valuation]
        exact lt_of_le_of_lt (pp_within_block_bounded D w kernel_nonzero_3 (Or.inr ⟨transition_matrix_existence, hk⟩)) analytic_approx
      have t1 := triangle_inequality_valuation_map_and_derivation_transfer D w (kernel_nonzero_3 i0) (kernel_nonzero_3 i) (kernel_nonzero_3 drop_first_var_aeval)
      have t2 := triangle_inequality_valuation_map_and_derivation_transfer D w (kernel_nonzero_3 i) (kernel_nonzero_3 k) (kernel_nonzero_3 drop_first_var_aeval)
      rw [reciprocal_valuation_equal D w (kernel_nonzero_3 k) (kernel_nonzero_3 drop_first_var_aeval)] at t2
      rcases le_max_iff.1 t1 with h | h
      · exact absurd hx (not_lt.2 h)
      · rcases le_max_iff.1 (h.trans t2) with h' | h'
        · exact h'
        · exact absurd hy (not_lt.2 h')
  · have hR : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u ≤ (min_pair_ratio w u * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) ^ 14 := by
      by_cases hN : bounded_height_framework.valuation_dichotomy_main.witt_congruence_pair D w u
      · obtain ⟨hR, hjs, -, -⟩ := implies_chain_step hN
        rw [hR]
        calc (min_pair_ratio w u * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) ^ 6 * bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u ^ 8
            ≤ (min_pair_ratio w u * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) ^ 6 * (min_pair_ratio w u * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) ^ 8 := by
              gcongr
          _ = (min_pair_ratio w u * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) ^ 14 := by rw [← pow_add]
      · exact ((iterated_tower_bounds_2 hN).2).le
    rw [h_valuation] at hR
    refine hR.trans (le_of_eq ?_)
    rw [← mul_assoc, ← pow_two, mul_pow, ← pow_mul, ← pow_mul]

theorem valuation_bound_from_inequality {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b : F} {s N L : Γ}
    (hab : w a = w b) (hs1 : s ≤ 1) (quadratic_form_bound_by_rank : s ≤ w b / N)
    (h : w (a * b * derivative_ratio_valuation_dichotomy_main D (a / b) ^ 7) / N ^ 2 < s ^ 2 * (s * L ^ 7)) :
    w (derivative_ratio_valuation_dichotomy_main D (a / b)) < L := by
  by_contra hc
  push Not at hc
  have e : w (a * b * derivative_ratio_valuation_dichotomy_main D (a / b) ^ 7) / N ^ 2 = (w b / N) ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (a / b)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, hab]
    simp only [div_eq_mul_inv, pow_two, mul_inv]
    ac_rfl
  have h1 : s ^ 2 * (s * L ^ 7) ≤ (w b / N) ^ 2 * L ^ 7 :=
    mul_le_mul' (pow_le_pow_left' quadratic_form_bound_by_rank 2) (mul_le_of_le_one_left' hs1)
  have h2 : (w b / N) ^ 2 * L ^ 7 ≤ (w b / N) ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (a / b)) ^ 7 :=
    mul_le_mul_right (pow_le_pow_left' hc 7) _
  rw [e] at h
  exact absurd (h.trans_le (h1.trans h2)) (lt_irrefl _)

theorem valuation_min_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {X : Γ} (hX : X ≠ 0) (ht : S.base_valuation a = S.base_valuation b → S.base_valuation (derivative_ratio_valuation_dichotomy_main D (a / b)) < X) :
    S.base_valuation (derivative_ratio_valuation_dichotomy_main D ((if S.base_valuation b < S.base_valuation a then a else b) /
      (if S.w d b < S.w d a then a else b))) < X := by
  have h0 : (0 : Γ) < X := zero_lt_iff.2 hX
  have homogeneous_component_id : ∀ g : F, g ≠ 0 → S.base_valuation (derivative_ratio_valuation_dichotomy_main D (g / g)) < X := by
    intro g hg
    rw [div_self hg]
    simp [derivative_ratio_valuation_dichotomy_main, h0]
  by_cases h1 : S.base_valuation b < S.base_valuation a
  · rw [if_pos h1, if_pos (one_d_propagation.directional_valuation_preserves_order S d h1)]
    exact homogeneous_component_id a ha
  · rw [if_neg h1]
    by_cases h2 : S.w d b < S.w d a
    · rw [if_pos h2]
      have hab : S.base_valuation a = S.base_valuation b :=
        le_antisymm (not_lt.1 h1) (derivation_weight_monotone_valuation_map_and_derivation_transfer S d h2.le)
      have e : derivative_ratio_valuation_dichotomy_main D (b / a) = -derivative_ratio_valuation_dichotomy_main D (a / b) := by
        rw [one_d_propagation.val_div_eq_sub hb ha, one_d_propagation.val_div_eq_sub ha hb]
        ring
      rw [e, Valuation.map_neg]
      exact ht hab
    · rw [if_neg h2]
      exact homogeneous_component_id b hb


theorem quadratic_form_valuation_upper_bounds {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (h0 : u 0 ≠ 0) :
    min_pair_ratio w u ≤ 1 ∧ min_pair_ratio w u ≤ max (w (u 0)) (w (u 1)) / norm_sup w u ∧
      min_pair_ratio w u ≤ max (w (u 2)) (w (u 3)) / norm_sup w u := by
  have hN : norm_sup w u ≠ 0 := by
    intro hN
    have h := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    change w (u 0) ≤ norm_sup w u at h
    rw [hN] at h
    exact (Valuation.ne_zero_iff _).2 h0 (le_antisymm h zero_le)
  have h1 : min_pair_ratio w u ≤ max (w (u 0)) (w (u 1)) / norm_sup w u :=
    one_d_propagation.division_monotone_right_valuation_injectivity_and_permutation_symmetry _ (min_le_left _ _)
  refine ⟨h1.trans ?_, h1, one_d_propagation.division_monotone_right_valuation_injectivity_and_permutation_symmetry _ (min_le_right _ _)⟩
  calc max (w (u 0)) (w (u 1)) / norm_sup w u ≤ norm_sup w u / norm_sup w u := by
        apply one_d_propagation.division_monotone_right_valuation_injectivity_and_permutation_symmetry
        rw [one_d_propagation.valuation_max_of_four_explicit]
        exact le_max_left _ _
    _ = 1 := div_self hN

theorem lam_valuation_direction_commute {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0)
    (hL : S.base_valuation (lam D (sorted_index_map S.base_valuation u)) ≠ 0)
    (height_zero_one_bound : S.base_valuation (u 0) = S.base_valuation (u 1) → S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) < S.base_valuation (lam D (sorted_index_map S.base_valuation u)))
    (h23 : S.base_valuation (u 2) = S.base_valuation (u 3) → S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) < S.base_valuation (lam D (sorted_index_map S.base_valuation u))) :
    S.w d (lam D (sorted_index_map S.base_valuation u)) = S.w d (lam D (sorted_index_map (S.w d) u)) := by
  obtain ⟨-, a1, -, a3⟩ := one_d_propagation.pairwise_min_sort_explicit S.base_valuation u
  obtain ⟨-, g23_has_valuation_one, -, card_le_two_pow_threshold⟩ := one_d_propagation.pairwise_min_sort_explicit (S.w d) u
  have s1 := valuation_min_ratio_bound S d (kernel_nonzero_3 0) (kernel_nonzero_3 1) hL height_zero_one_bound
  have main_theorem_chain_2_main_implication_chains := valuation_min_ratio_bound S d (kernel_nonzero_3 2) (kernel_nonzero_3 3) hL h23
  rw [← a1, ← g23_has_valuation_one] at s1
  rw [← a3, ← card_le_two_pow_threshold] at main_theorem_chain_2_main_implication_chains
  have nz := one_d_propagation.pairwise_min_nonzero S.base_valuation u kernel_nonzero_3
  have nonvanishing_exists := one_d_propagation.pairwise_min_nonzero (S.w d) u kernel_nonzero_3
  have key : lam D (sorted_index_map (S.w d) u) = lam D (sorted_index_map S.base_valuation u) -
      (derivative_ratio_valuation_dichotomy_main D (sorted_index_map S.base_valuation u 1 / sorted_index_map (S.w d) u 1) - derivative_ratio_valuation_dichotomy_main D (sorted_index_map S.base_valuation u 3 / sorted_index_map (S.w d) u 3)) := by
    simp only [lam]
    rw [one_d_propagation.val_div_eq_sub (nonvanishing_exists 1) (nonvanishing_exists 3),
      one_d_propagation.val_div_eq_sub (nz 1) (nz 3),
      one_d_propagation.val_div_eq_sub (nz 1) (nonvanishing_exists 1),
      one_d_propagation.val_div_eq_sub (nz 3) (nonvanishing_exists 3)]
    ring
  have hE := one_d_propagation.directional_valuation_preserves_order S d (Valuation.map_sub_lt _ s1 main_theorem_chain_2_main_implication_chains)
  rw [key, Valuation.map_sub_eq_of_lt_left _ hE]

theorem valuation_order_transfer_on_set {F : Type} [Field F] {w w' : Valuation F Γ} {T : Set F}
    (hT : ∀ g ∈ T, (w g ≤ 1 ↔ w' g ≤ 1)) {a b : F} (hb : b ≠ 0) (hm : a / b ∈ T)
    (h : w a ≤ w b) : w' a ≤ w' b := by
  have h1 : w (a / b) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))]
    exact h
  have h2 := (hT _ hm).1 h1
  rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb))] at h2

theorem edge_lam_valuation_existence : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S y).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S y).base_valuation u ∧
      ∀ d, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S y).w d) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S y).w d) u) →
    (∀ y d, (C.S y).w d (lam D (sorted_index_map (C.S y).base_valuation u)) = (C.S y).w d (lam D (sorted_index_map ((C.S y).w d) u))) ∧
    ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ permuted_extended_span_set D ((C.S y).δ d) (C.q y d) u,
      (C.S y).w d h = (C.S y).w d (lam D (sorted_index_map (C.S y).base_valuation u)) ∧
      (C.S y').w d' h = (C.S y').w d' (lam D (sorted_index_map (C.S y').base_valuation u)) := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C hz
  have kernel_nonzero_3 := sub_equiv_inductive_4.ne
  have h_group_prop := hG.1.2.2.2.2.2
  have first : ∀ y d, (C.S y).w d (lam D (sorted_index_map (C.S y).base_valuation u)) =
      (C.S y).w d (lam D (sorted_index_map ((C.S y).w d) u)) := by
    intro y d
    obtain ⟨⟨q0, zero_character_bounded_denominator⟩, ideal_restriction_norm_bound⟩ := one_d_propagation.derivation_valuation_power_bound_valuation_injectivity_and_permutation_symmetry hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y
    have h_last_component_3 := (ideal_restriction_norm_bound q0 zero_character_bounded_denominator).1
    have aeval_homogeneous_scaling_span_integrality_transcendence : (C.S y).base_valuation 2 < 1 := one_d_propagation.sth_weight_of_two_lt_one (C.S y)
    have hnn := (hz y).1
    have hT := (h_group_prop K F D u sub_equiv_inductive_4 (C.S y).base_valuation (C.S y).δ0 q0 aeval_homogeneous_scaling_span_integrality_transcendence (C.S y).alpha_idempotent_on_projection zero_character_bounded_denominator h_last_component_3 hnn).1
    obtain ⟨hL, -, hep, -⟩ :=
      main_valuation_bound_theorem_valuation_map_and_derivation_transfer hG K F D u sub_equiv_inductive_4 (C.S y).base_valuation (C.S y).δ0 q0 aeval_homogeneous_scaling_span_integrality_transcendence (C.S y).alpha_idempotent_on_projection zero_character_bounded_denominator h_last_component_3 hnn
    rw [hep] at hT
    obtain ⟨hs1, hsa, quadratic_form_bound_by_rank⟩ := quadratic_form_valuation_upper_bounds (C.S y).base_valuation u (kernel_nonzero_3 0)
    apply lam_valuation_direction_commute (C.S y) d u kernel_nonzero_3 hL
    · intro ht
      refine valuation_bound_from_inequality D _ ht hs1 (hsa.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_left _ _) hT
    · intro ht
      refine valuation_bound_from_inequality D _ ht hs1 (quadratic_form_bound_by_rank.trans_eq (by rw [ht, max_self])) ?_
      exact lt_of_le_of_lt (le_max_right _ _) hT
  refine ⟨first, ?_⟩
  have spectral_sl2_analytic : ∀ y (d : (C.S y).Dir) (i k : Fin 4), (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      (C.S y).w d (derivative_ratio_valuation_dichotomy_main D (u i / u k)) = (C.S y).w d (lam D (sorted_index_map (C.S y).base_valuation u)) ∧
        (C.S y).w d (derivative_ratio_valuation_dichotomy_main D (u i / u k)) ≠ 0 := by
    intro y d i k hi hk h0 h1 h2 h3
    have aeval_homogeneous_scaling_span_integrality_transcendence : (C.S y).w d 2 < 1 := by
      rw [one_d_propagation.valuation_of_two_agrees]
      exact one_d_propagation.sth_weight_of_two_lt_one _
    obtain ⟨hL, hom, -, -⟩ := main_valuation_bound_theorem_valuation_map_and_derivation_transfer hG K F D u sub_equiv_inductive_4 ((C.S y).w d) ((C.S y).δ d) (C.q y d)
      aeval_homogeneous_scaling_span_integrality_transcendence ((C.S y).ap d) (C.frob y d)
      (one_d_propagation.bound_under_permutation hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y d).1 ((hz y).2 d)
    have e := hom i k hi hk h0 h1 h2 h3
    exact ⟨e.trans (first y d).symm, e ▸ hL⟩
  intro y d y' d' he
  obtain ⟨-, -, h_edge_prop, -, hE⟩ := C.edge ⟨y, d⟩ ⟨y', d'⟩ he
  have mem : ∀ i j : Fin 4, u j / u i ∈ permuted_extended_span_set D ((C.S y).δ d) (C.q y d) u := fun i j =>
    membership_in_solution_set (degree_quotient_bound (base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D _ u j j j).2.1)
      (base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D _ u i i i).2.1)) (by norm_num)
      (div_ne_zero (kernel_nonzero_3 j) (kernel_nonzero_3 i))
  have tr : ∀ i j : Fin 4, (C.S y).w d (u j) ≤ (C.S y).w d (u i) →
      (C.S y').w d' (u j) ≤ (C.S y').w d' (u i) := fun i j h =>
    valuation_order_transfer_on_set (fun g hg => (hE g hg).2.2) (kernel_nonzero_3 i) (mem i j) h
  have go : ∀ i k : Fin 4, (i = 0 ∨ i = 1) → (k = 2 ∨ k = 3) →
      (C.S y).w d (u 0) ≤ (C.S y).w d (u i) → (C.S y).w d (u 1) ≤ (C.S y).w d (u i) →
      (C.S y).w d (u 2) ≤ (C.S y).w d (u k) → (C.S y).w d (u 3) ≤ (C.S y).w d (u k) →
      ∃ h ∈ permuted_extended_span_set D ((C.S y).δ d) (C.q y d) u,
        (C.S y).w d h = (C.S y).w d (lam D (sorted_index_map (C.S y).base_valuation u)) ∧
        (C.S y').w d' h = (C.S y').w d' (lam D (sorted_index_map (C.S y').base_valuation u)) := by
    intro i k hi hk h0 h1 h2 h3
    obtain ⟨e, ne⟩ := spectral_sl2_analytic y d i k hi hk h0 h1 h2 h3
    refine ⟨derivative_ratio_valuation_dichotomy_main D (u i / u k), membership_in_solution_set
      (base_list_membership_in_power_set (closure_under_operations_valuation_map_and_derivation_transfer D _ u i k k).2.2.2.1) (by norm_num)
      ((Valuation.ne_zero_iff _).1 ne), e, ?_⟩
    exact (spectral_sl2_analytic y' d' i k hi hk (tr _ _ h0) (tr _ _ h1) (tr _ _ h2) (tr _ _ h3)).1
  rcases le_total ((C.S y).w d (u 0)) ((C.S y).w d (u 1)) with height_zero_one_bound | height_zero_one_bound <;>
    rcases le_total ((C.S y).w d (u 2)) ((C.S y).w d (u 3)) with h23 | h23
  · exact go 1 3 (Or.inr rfl) (Or.inr rfl) height_zero_one_bound le_rfl h23 le_rfl
  · exact go 1 2 (Or.inr rfl) (Or.inl rfl) height_zero_one_bound le_rfl le_rfl h23
  · exact go 0 3 (Or.inl rfl) (Or.inr rfl) le_rfl height_zero_one_bound h23 le_rfl
  · exact go 0 2 (Or.inl rfl) (Or.inl rfl) le_rfl height_zero_one_bound le_rfl h23

def bounded_integer_exponent_product {F : Type} [Field F] (N : ℕ) (L : List F) (g : F) : Prop :=
  ∃ e : Fin L.length → ℤ, (∀ i, |e i| ≤ N) ∧ (∀ i, L.get i = 0 → e i = 0) ∧
    g = ∏ i, L.get i ^ e i

theorem bounded_exponent_product_member_of_span {F : Type} [Field F] {N : ℕ} {L : List F} {g : F}
    (h : bounded_integer_exponent_product N L g) : g ∈ bounded_integer_span_derivation_valuation_complex N L := by
  obtain ⟨e, he, -, hg⟩ := h
  exact ⟨e, he, hg⟩

theorem bounded_product_monotone_bound {F : Type} [Field F] {a b : ℕ} {L : List F} {g : F} (hab : a ≤ b)
    (h : bounded_integer_exponent_product a L g) : bounded_integer_exponent_product b L g := by
  obtain ⟨e, he, hz, hg⟩ := h
  exact ⟨e, fun i => (he i).trans (by exact_mod_cast hab), hz, hg⟩

theorem list_element_bounded_product {F : Type} [Field F] {L : List F} {x : F} (hx : x ∈ L) (h0 : x ≠ 0) :
    bounded_integer_exponent_product 1 L x := by
  obtain ⟨n, hn⟩ := List.mem_iff_get.1 hx
  refine ⟨Pi.single n 1, fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases h : i = n
    · subst h; simp
    · simp [h]
  · by_cases h : i = n
    · subst h; exact absurd (hn ▸ hi) h0
    · simp [h]
  · rw [Fintype.prod_eq_single n (fun i hi => by simp [hi]), ← hn]
    simp

theorem bounded_product_mul {F : Type} [Field F] {a b : ℕ} {L : List F} {g h : F}
    (hg : bounded_integer_exponent_product a L g) (hh : bounded_integer_exponent_product b L h) : bounded_integer_exponent_product (a + b) L (g * h) := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  obtain ⟨f, hf, hz', rfl⟩ := hh
  refine ⟨e + f, fun i => ?_, fun i hi => by simp [hz i hi, hz' i hi], ?_⟩
  · simp only [Pi.add_apply]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (he i) (hf i))
  · rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h0 : L.get i = 0
    · simp [hz i h0, hz' i h0]
    · rw [Pi.add_apply, zpow_add₀ h0]

theorem bounded_product_inv {F : Type} [Field F] {a : ℕ} {L : List F} {g : F}
    (hg : bounded_integer_exponent_product a L g) : bounded_integer_exponent_product a L g⁻¹ := by
  obtain ⟨e, he, hz, rfl⟩ := hg
  refine ⟨-e, fun i => by simpa [abs_neg] using he i, fun i hi => by simp [hz i hi], ?_⟩
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

theorem bounded_product_div {F : Type} [Field F] {a b : ℕ} {L : List F} {g h : F}
    (hg : bounded_integer_exponent_product a L g) (hh : bounded_integer_exponent_product b L h) : bounded_integer_exponent_product (a + b) L (g / h) := by
  rw [div_eq_mul_inv]
  exact bounded_product_mul hg (bounded_product_inv hh)

theorem bounded_product_pow {F : Type} [Field F] {a : ℕ} {L : List F} {g : F}
    (hg : bounded_integer_exponent_product a L g) (n : ℕ) : bounded_integer_exponent_product (n * a) L (g ^ n) := by
  induction n with
  | zero => exact ⟨0, fun i => by simp, fun i _ => rfl, by simp⟩
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact bounded_product_mul ih hg

theorem tuple_component_in_extended_generator_list {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i : Fin 4) : u i ∈ bounded_height_framework.valuation_dichotomy_main.test_list D δ u := by
  simp only [bounded_height_framework.valuation_dichotomy_main.test_list, List.mem_append, List.mem_cons, List.mem_ofFn]
  exact Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))

theorem derivation_of_ratio_in_span {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : derivative_ratio_valuation_dichotomy_main D (u i / u j) ∈ bounded_height_framework.valuation_dichotomy_main.test_list D δ u := by
  simp only [bounded_height_framework.valuation_dichotomy_main.test_list, List.mem_append, List.mem_cons, List.mem_ofFn, List.mem_flatMap,
    List.mem_finRange, true_and]
  exact Or.inl (Or.inr ⟨i, Or.inl (Or.inr ⟨j, rfl⟩)⟩)

theorem mem_valuation_set {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) : sum_ratio_term D δ u ∈ bounded_height_framework.valuation_dichotomy_main.test_list D δ u := by
  simp only [bounded_height_framework.valuation_dichotomy_main.test_list, List.mem_append, List.mem_ofFn]
  exact Or.inr ⟨0, rfl⟩

theorem valuation_of_one_is_zero_valuation_map_and_derivation_transfer : valuation_int_part (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, one_d_propagation.grade_zero_of_lex_element]
  simp

theorem valuation_nonneg_of_le_one {x : Γ} (hx : log_cubed_bound x = 0) (h : x ≤ 1) : 0 ≤ valuation_int_part x := by
  by_cases h0 : x = 0
  · rw [h0]; simp [valuation_int_part]
  unfold log_cubed_bound at hx
  unfold valuation_int_part
  rw [dif_neg h0] at hx ⊢
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_one, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  simp at h
  rcases h with h | ⟨_, h⟩
  · linarith
  · linarith

theorem valuation_mul_valuation_map_and_derivation_transfer {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b :=
  (one_d_propagation.valuation_multiplicative_valuation_injectivity_and_permutation_symmetry ha hb).2

theorem valuation_inv_valuation_map_and_derivation_transfer {a : Γ} (ha : a ≠ 0) : valuation_int_part a⁻¹ = -valuation_int_part a := by
  have h := valuation_mul_valuation_map_and_derivation_transfer ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, valuation_of_one_is_zero_valuation_map_and_derivation_transfer] at h
  linarith

theorem valuation_div_valuation_map_and_derivation_transfer {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a / b) = valuation_int_part a - valuation_int_part b := by
  rw [div_eq_mul_inv, valuation_mul_valuation_map_and_derivation_transfer ha (inv_ne_zero hb), valuation_inv_valuation_map_and_derivation_transfer hb]
  ring

theorem valuation_pow_valuation_map_and_derivation_transfer {a : Γ} (ha : a ≠ 0) (n : ℕ) : valuation_int_part (a ^ n) = n * valuation_int_part a := by
  induction n with
  | zero => rw [pow_zero, valuation_of_one_is_zero_valuation_map_and_derivation_transfer]; simp
  | succ n ih =>
    rw [pow_succ, valuation_mul_valuation_map_and_derivation_transfer (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem lam_valuation_nonneg {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {B : Set F} (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (weighted_matrix_sum : F → F) (d : S.Dir) (h : subalgebra_stability_property S weighted_matrix_sum B d) (w' : Valuation F Γ) :
    0 ≤ valuation_int_part (S.w d (lam D (sorted_index_map w' u))) := by
  obtain ⟨R, hR, h_transform_set⟩ := h
  obtain ⟨a, ha⟩ : ∃ i, sorted_index_map w' u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, sorted_index_map w' u 3 = u i := ⟨_, rfl⟩
  have hl : lam D (sorted_index_map w' u) = D (u a / u b) * (u b / u a) := by
    rw [show lam D (sorted_index_map w' u) = D (sorted_index_map w' u 1 / sorted_index_map w' u 3) / (sorted_index_map w' u 1 / sorted_index_map w' u 3) from rfl,
      ha, hb, div_eq_mul_inv (D _), inv_div]
  have mem : ∀ i, u i ∈ R ∧ (u i)⁻¹ ∈ R := fun i => hR (u i) (hB (Or.inl ⟨i, rfl⟩))
  have hU : u a / u b ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem a).1 (mem b).2
  have hU' : u b / u a ∈ R := by rw [div_eq_mul_inv]; exact R.mul_mem (mem b).1 (mem a).2
  have l_eq_x : lam D (sorted_index_map w' u) ∈ R := by rw [hl]; exact R.mul_mem (h_transform_set _ hU).1 hU'
  exact (h_transform_set _ l_eq_x).2.2.2

theorem lam_valuation_nonneg_alg_closed (hG : bounded_by_power_set) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (sub_equiv_inductive_4 : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (h_extra_12 : valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => e = 0 ∨ 7 ≤ e)) {w : Valuation F Γ} {δ q : F → F}
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q) (ideal_restriction_norm_bound : main_arithmetic_geometry_results D w δ q u)
    (hnn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u < bounded_height_framework.valuation_dichotomy_main.pair_sup D w u) (homogeneous_lift_valuation_coefficient_matrix_encoding : valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u) = 0)
    (v : Valuation F Γ) (boolean_component_weight : theory_with_continuous_lub K v) (ht : ∃ t, valuation_int_part (v t) = 1)
    (hD : ∀ g, D g ≠ 0 → (0 ≤ valuation_int_part (v g) → 0 ≤ valuation_int_part (v (D g))) ∧ -1 ≤ valuation_int_part (v (D g)) - valuation_int_part (v g))
    (hT : ∀ g ∈ permuted_extended_span_set D δ q u, valuation_int_part (w g) = valuation_int_part (v g) ∧ (w g ≤ 1 → v g ≤ 1)) :
    0 ≤ valuation_int_part (w (lam D (sorted_index_map w u))) := by
  have kernel_nonzero_3 := sub_equiv_inductive_4.ne
  have hQ : ∀ {N : ℕ} {g : F}, bounded_integer_exponent_product N (bounded_height_framework.valuation_dichotomy_main.test_list D δ u ++
      (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => specific_polynomial_list D δ q (u ∘ σ)) g →
      N ≤ 400 → g ∈ permuted_extended_span_set D δ q u := fun h hN => bounded_exponent_product_member_of_span (bounded_product_monotone_bound hN h)
  have prob_ind_bounds : ∀ i, bounded_integer_exponent_product 1 (bounded_height_framework.valuation_dichotomy_main.test_list D δ u ++
      (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => specific_polynomial_list D δ q (u ∘ σ)) (u i) :=
    fun i => list_element_bounded_product (List.mem_append_left _ (tuple_component_in_extended_generator_list D δ u i)) (kernel_nonzero_3 i)
  have h_ratio_in_span : ∀ i j, u i / u j ∈ permuted_extended_span_set D δ q u := fun i j =>
    hQ (bounded_product_div (prob_ind_bounds i) (prob_ind_bounds j)) (by norm_num)
  have h_w_ne_zero_2 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun h => (Valuation.ne_zero_iff w).2 h
  have valuation_of_nonzero_ne_zero : ∀ {x : F}, x ≠ 0 → v x ≠ 0 := fun h => (Valuation.ne_zero_iff v).2 h
  obtain ⟨a, ha⟩ : ∃ i, sorted_index_map w u 1 = u i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ i, sorted_index_map w u 3 = u i := ⟨_, rfl⟩
  have is_homogeneous : lam D (sorted_index_map w u) = derivative_ratio_valuation_dichotomy_main D (u a / u b) := by
    rw [show lam D (sorted_index_map w u) = derivative_ratio_valuation_dichotomy_main D (sorted_index_map w u 1 / sorted_index_map w u 3) from rfl, ha, hb]
  obtain ⟨h_coeff_ne_zero_3, -, hep, -⟩ := main_valuation_bound_theorem_valuation_map_and_derivation_transfer hG K F D u sub_equiv_inductive_4 w δ q h2 hap hfr ideal_restriction_norm_bound hnn
  rw [is_homogeneous] at h_coeff_ne_zero_3 hep ⊢
  have h_rank_sum_ne_zero_2 : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u ≠ 0 := (hG.1.2.1 K F D u sub_equiv_inductive_4 w δ q h2 hap hfr).1
  have h_group_prop := hG.1.2.2.2.2.2 K F D u sub_equiv_inductive_4 w δ q h2 hap hfr ideal_restriction_norm_bound hnn
  have hnA : norm_sup w u = max (w (u a)) (w (u b)) := by
    rw [one_d_propagation.valuation_max_of_four_explicit, ← one_d_propagation.valuation_of_min_pair_01 w u,
      ← one_d_propagation.valuation_of_min_pair_23 w u, ha, hb]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u = min (w (u a)) (w (u b)) / max (w (u a)) (w (u b)) := by
    unfold min_pair_ratio
    rw [hnA, ← one_d_propagation.valuation_of_min_pair_01 w u, ← one_d_propagation.valuation_of_min_pair_23 w u,
      ha, hb]
  obtain ⟨k, l, exists_compatible_beta, h_compatible, h_last_component_11⟩ : ∃ k l, ((k = a ∧ l = b) ∨ (k = b ∧ l = a)) ∧
      min_pair_ratio w u = w (u k / u l) ∧ norm_sup w u = w (u l) := by
    rcases le_total (w (u a)) (w (u b)) with h | h
    · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, by rw [eval2_homogeneous_scaling_compatible_embedding_lifting, min_eq_left h, max_eq_right h, map_div₀],
        by rw [hnA, max_eq_right h]⟩
    · exact ⟨b, a, Or.inr ⟨rfl, rfl⟩, by rw [eval2_homogeneous_scaling_compatible_embedding_lifting, min_eq_right h, max_eq_left h, map_div₀],
        by rw [hnA, max_eq_left h]⟩
  have moller_remainder : ∀ i, v (u i) ≤ v (u l) := by
    intro i
    have hw : w (u i / u l) ≤ 1 := by
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (kernel_nonzero_3 l)), ← h_last_component_11]
      exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    have hv1 := (hT _ (h_ratio_in_span i l)).2 hw
    rwa [map_div₀, div_le_one₀ ((Valuation.pos_iff v).2 (kernel_nonzero_3 l))] at hv1
  have h_norm_sup : norm_sup v u = v (u l) :=
    le_antisymm (Finset.sup_le fun i _ => moller_remainder i) (Finset.le_sup (f := fun i => v (u i))
      (Finset.mem_univ l))
  have h_val_div_power : valuation_int_part (min_pair_ratio w u) = valuation_int_part (v (u k)) - valuation_int_part (v (u l)) := by
    rw [h_compatible, (hT _ (h_ratio_in_span k l)).1, map_div₀, valuation_div_valuation_map_and_derivation_transfer (valuation_of_nonzero_ne_zero (kernel_nonzero_3 k)) (valuation_of_nonzero_ne_zero (kernel_nonzero_3 l))]
  have add_order_eq_n : valuation_int_part (min_pair_ratio w u) = 0 ∨ 7 ≤ valuation_int_part (min_pair_ratio w u) := by
    have h := h_extra_12 v boolean_component_weight (by obtain ⟨t, ht⟩ := ht; exact ⟨t, by rw [ht]⟩) k
    rw [h_val_div_power, ← h_norm_sup]
    exact h
  have h_bound_26 : u a / u b ≠ 0 := div_ne_zero (kernel_nonzero_3 a) (kernel_nonzero_3 b)
  have homogeneous_aeval_eq_zero_implies_zero : derivative_ratio_valuation_dichotomy_main D (u a / u b) ≠ 0 := fun h => h_coeff_ne_zero_3 (by rw [h, map_zero])
  have h_mul_le_5 : D (u a / u b) ≠ 0 := fun h => homogeneous_aeval_eq_zero_implies_zero (by simp [derivative_ratio_valuation_dichotomy_main, h])
  have h_in_span_2 : derivative_ratio_valuation_dichotomy_main D (u a / u b) ∈ permuted_extended_span_set D δ q u :=
    hQ (list_element_bounded_product (List.mem_append_left _ (derivation_of_ratio_in_span D δ u a b)) homogeneous_aeval_eq_zero_implies_zero)
      (by norm_num)
  have aeval_eq_pr : valuation_int_part (w (derivative_ratio_valuation_dichotomy_main D (u a / u b))) = valuation_int_part (v (D (u a / u b))) - valuation_int_part (v (u a / u b)) := by
    rw [(hT _ h_in_span_2).1, show derivative_ratio_valuation_dichotomy_main D (u a / u b) = D (u a / u b) / (u a / u b) from rfl, map_div₀,
      valuation_div_valuation_map_and_derivation_transfer (valuation_of_nonzero_ne_zero h_mul_le_5) (valuation_of_nonzero_ne_zero h_bound_26)]
  have hvU : valuation_int_part (v (u a / u b)) = valuation_int_part (v (u a)) - valuation_int_part (v (u b)) := by
    rw [map_div₀, valuation_div_valuation_map_and_derivation_transfer (valuation_of_nonzero_ne_zero (kernel_nonzero_3 a)) (valuation_of_nonzero_ne_zero (kernel_nonzero_3 b))]
  have h_sc_ne_zero : min_pair_ratio w u ≠ 0 := by rw [h_compatible]; exact h_w_ne_zero_2 (div_ne_zero (kernel_nonzero_3 k) (kernel_nonzero_3 l))
  have h_w_ne_zero_6 : w (derivative_ratio_valuation_dichotomy_main D (u a / u b)) ≠ 0 := h_coeff_ne_zero_3
  set P := min_pair_ratio w u * (min_pair_ratio w u * w (derivative_ratio_valuation_dichotomy_main D (u a / u b)) ^ 7) with hP
  have h_coeff_times_val_eq_p : min_pair_ratio w u * bounded_height_framework.valuation_dichotomy_main.pair_sup D w u = P := by rw [hep]
  have hP0 : P ≠ 0 := mul_ne_zero h_sc_ne_zero (mul_ne_zero h_sc_ne_zero (pow_ne_zero _ h_w_ne_zero_6))
  have pt_continuous_and_height_bound : valuation_int_part P = 2 * valuation_int_part (min_pair_ratio w u) + 7 * valuation_int_part (w (derivative_ratio_valuation_dichotomy_main D (u a / u b))) := by
    rw [hP, valuation_mul_valuation_map_and_derivation_transfer h_sc_ne_zero (mul_ne_zero h_sc_ne_zero (pow_ne_zero _ h_w_ne_zero_6)),
      valuation_mul_valuation_map_and_derivation_transfer h_sc_ne_zero (pow_ne_zero _ h_w_ne_zero_6), valuation_pow_valuation_map_and_derivation_transfer h_w_ne_zero_6]
    push_cast
    ring
  have v_le_bound_expr : valuation_int_part P ≤ 0 := by
    by_cases hN : witt_congruence_pair D w u
    · obtain ⟨hR, hjs, -, -⟩ := h_group_prop.2.2 hN
      rw [h_coeff_times_val_eq_p] at hR hjs
      have h_case_bound_2 : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u =
          w ((∏ i, u i) * sum_ratio_term D δ u ^ 7 * u l ^ 3) := by
        unfold bounded_height_framework.valuation_dichotomy_main.case_bound
        rw [if_pos hN, h_last_component_11, map_mul w _ (u l ^ 3), map_pow w (u l)]
      rw [h_case_bound_2] at hR hjs
      have valuation_bound_submodule_2 : w ((∏ i, u i) * sum_ratio_term D δ u ^ 7 * u l ^ 3) ≠ 0 := by
        intro h0
        apply h_rank_sum_ne_zero_2
        rw [hR, h0]
        simp
      have j_squared_eq_neg_one : sum_ratio_term D δ u ≠ 0 := by
        intro h0
        apply valuation_bound_submodule_2
        simp [h0]
      have exponent_q_P : bounded_integer_exponent_product 14 (bounded_height_framework.valuation_dichotomy_main.test_list D δ u ++
          (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => specific_polynomial_list D δ q (u ∘ σ))
          ((∏ i, u i) * sum_ratio_term D δ u ^ 7 * u l ^ 3) := by
        rw [Fin.prod_univ_four]
        exact bounded_product_mul (bounded_product_mul (bounded_product_mul (bounded_product_mul
          (bounded_product_mul (prob_ind_bounds 0) (prob_ind_bounds 1)) (prob_ind_bounds 2)) (prob_ind_bounds 3))
          (bounded_product_pow (list_element_bounded_product (List.mem_append_left _ (mem_valuation_set D δ u))
            j_squared_eq_neg_one) 7)) (bounded_product_pow (prob_ind_bounds l) 3)
      have seq_E2_toM : bounded_integer_exponent_product 11 (bounded_height_framework.valuation_dichotomy_main.test_list D δ u ++
          (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ => specific_polynomial_list D δ q (u ∘ σ))
          (u k / u l * (u k / u l * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7)) :=
        bounded_product_mul (bounded_product_div (prob_ind_bounds k) (prob_ind_bounds l)) (bounded_product_mul
          (bounded_product_div (prob_ind_bounds k) (prob_ind_bounds l)) (bounded_product_pow (list_element_bounded_product
            (List.mem_append_left _ (derivation_of_ratio_in_span D δ u a b)) homogeneous_aeval_eq_zero_implies_zero) 7))
      have hwP : w (u k / u l * (u k / u l * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7)) = P := by
        rw [hP, map_mul, map_mul, map_pow, ← h_compatible]
      have gg := hQ (bounded_product_div exponent_q_P seq_E2_toM) (by norm_num)
      have hlt : w ((∏ i, u i) * sum_ratio_term D δ u ^ 7 * u l ^ 3 /
          (u k / u l * (u k / u l * derivative_ratio_valuation_dichotomy_main D (u a / u b) ^ 7))) ≤ 1 := by
        rw [map_div₀, hwP]
        exact ((div_lt_one₀ (zero_lt_iff.2 hP0)).2 hjs).le
      have independent_on_Z := valuation_nonneg_of_le_one (boolean_component_weight.1 _) ((hT _ gg).2 hlt)
      rw [← (hT _ gg).1, map_div₀, hwP, valuation_div_valuation_map_and_derivation_transfer valuation_bound_submodule_2 hP0] at independent_on_Z
      have h_val_zero_2 : valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u) =
          6 * valuation_int_part P + 8 * valuation_int_part (w ((∏ i, u i) * sum_ratio_term D δ u ^ 7 * u l ^ 3)) := by
        rw [hR, valuation_mul_valuation_map_and_derivation_transfer (pow_ne_zero _ hP0) (pow_ne_zero _ valuation_bound_submodule_2),
          valuation_pow_valuation_map_and_derivation_transfer hP0, valuation_pow_valuation_map_and_derivation_transfer valuation_bound_submodule_2]
        push_cast
        ring
      omega
    · obtain ⟨-, hR⟩ := h_group_prop.2.1 hN
      rw [h_coeff_times_val_eq_p] at hR
      rw [hR, valuation_pow_valuation_map_and_derivation_transfer hP0] at homogeneous_lift_valuation_coefficient_matrix_encoding
      omega
  have compatible_subring := (hD _ h_mul_le_5).2
  have h_valuation_zero_5 : valuation_int_part (min_pair_ratio w u) = 0 := by omega
  have hab : valuation_int_part (v (u a)) = valuation_int_part (v (u b)) := by
    rcases exists_compatible_beta with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hD0 := (hD _ h_mul_le_5).1 (by omega)
  omega

theorem leaf_valuation_nonneg : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S y).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S y).base_valuation u ∧
      ∀ d, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S y).w d) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S y).w d) u) →
    ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ valuation_int_part ((C.S y).w d (lam D (sorted_index_map (C.S y).base_valuation u))) := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C hz y d hd
  rcases C.kinds y d with he | hf | ⟨v, boolean_component_weight, ht, hD, -, hT⟩
  · exact absurd he hd
  · exact lam_valuation_nonneg hB (C.S y) (C.q y d) d hf (C.S y).base_valuation
  · rw [(edge_lam_valuation_existence hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C hz).1 y d]
    have homogeneous_lift_valuation_coefficient_matrix_encoding : valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S y).w d) ((C.S y).δ d) u) = 0 :=
      ((hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C).1.2 y).1 d
    have aeval_homogeneous_scaling_span_integrality_transcendence : (C.S y).w d 2 < 1 := by
      rw [one_d_propagation.sth_weight_two_eq_dir_weight_two]
      exact one_d_propagation.sth_weight_of_two_lt_one (C.S y)
    exact lam_valuation_nonneg_alg_closed hG sub_equiv_inductive_4 h_extra_12 aeval_homogeneous_scaling_span_integrality_transcendence ((C.S y).ap d) (C.frob y d)
      (one_d_propagation.bound_under_permutation hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y d).1 ((hz y).2 d) homogeneous_lift_valuation_coefficient_matrix_encoding
      v boolean_component_weight ht hD hT

theorem finsum_nonneg_eq_zero_implies_zero {α : Type} (f : α → ℤ) (hfin : {d | f d ≠ 0}.Finite)
    (h0 : ∀ d, 0 ≤ f d) (hs : ∑ᶠ d, f d = 0) (d : α) : f d = 0 := by
  have := single_le_finsum d (f := f) hfin h0
  have := h0 d
  omega

theorem edge_height_decrease {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T)
    (g : C.V → F)
    (h_edge_surj : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (d : (C.S y).Dir) (y' : C.V) (d' : (C.S y').Dir) (he : C.Edge ⟨y, d⟩ ⟨y', d'⟩) :
    ∃ len : ℝ, 0 < len ∧ log_cubed_bound ((C.S y').base_valuation (g y')) =
      log_cubed_bound ((C.S y).base_valuation (g y)) - len * (valuation_int_part ((C.S y).w d (g y)) : ℝ) := by
  obtain ⟨h, hT, h1, h2⟩ := h_edge_surj y d y' d' he
  obtain ⟨-, -, len, hlen, hl⟩ := C.edge _ _ he
  have linear_le_tower := (hl h hT).2.1
  simp only at linear_le_tower
  rw [h1, h2, (C.S y').size, (C.S y).size] at linear_le_tower
  exact ⟨len, hlen, linear_le_tower⟩

theorem max_height_node_valuation_nonneg {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T)
    (g : C.V → F)
    (multi_index_state_construction : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ valuation_int_part ((C.S y).w d (g y)))
    (h_edge_surj : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (hy : ∀ z, log_cubed_bound ((C.S z).base_valuation (g z)) ≤ log_cubed_bound ((C.S y).base_valuation (g y))) (d : (C.S y).Dir) :
    0 ≤ valuation_int_part ((C.S y).w d (g y)) := by
  by_cases he : ∃ e', C.Edge ⟨y, d⟩ e'
  · obtain ⟨⟨y', d'⟩, he⟩ := he
    obtain ⟨len, hlen, hl⟩ := edge_height_decrease C g h_edge_surj y d y' d' he
    have hz := hy y'
    have hpos : (0 : ℝ) ≤ len * (valuation_int_part ((C.S y).w d (g y)) : ℝ) := by linarith
    have : (0 : ℝ) ≤ (valuation_int_part ((C.S y).w d (g y)) : ℝ) := (mul_nonneg_iff_of_pos_left hlen).mp hpos
    exact_mod_cast this
  · exact multi_index_state_construction y d he

theorem max_height_node_valuation_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {B : Set F} {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T)
    (g : C.V → F)
    (multi_index_state_construction : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ valuation_int_part ((C.S y).w d (g y)))
    (h_edge_surj : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y'))
    (y : C.V) (hy : ∀ z, log_cubed_bound ((C.S z).base_valuation (g z)) ≤ log_cubed_bound ((C.S y).base_valuation (g y))) :
    (∀ d, valuation_int_part ((C.S y).w d (g y)) = 0) ∧ ∀ d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ →
      log_cubed_bound ((C.S y').base_valuation (g y')) = log_cubed_bound ((C.S y).base_valuation (g y)) := by
  have h0 : ∀ d, valuation_int_part ((C.S y).w d (g y)) = 0 := fun d =>
    finsum_nonneg_eq_zero_implies_zero (fun d => valuation_int_part ((C.S y).w d (g y))) ((C.S y).fin (g y))
      (max_height_node_valuation_nonneg C g multi_index_state_construction h_edge_surj y hy) ((C.S y).sum (g y)) d
  refine ⟨h0, fun d y' d' he => ?_⟩
  obtain ⟨len, -, hl⟩ := edge_height_decrease C g h_edge_surj y d y' d' he
  rw [hl, h0 d]
  simp

theorem constant_height_all_nodes {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → (F → F) → Set F} (C : search_tree_structure D B T) (g : C.V → F)
    (hg : ∀ y, g y ≠ 0)
    (multi_index_state_construction : ∀ y d, (¬ ∃ e', C.Edge ⟨y, d⟩ e') → 0 ≤ valuation_int_part ((C.S y).w d (g y)))
    (h_edge_surj : ∀ y d y' d', C.Edge ⟨y, d⟩ ⟨y', d'⟩ → ∃ h ∈ T ((C.S y).δ d) (C.q y d),
      (C.S y).w d h = (C.S y).w d (g y) ∧ (C.S y').w d' h = (C.S y').w d' (g y')) :
    ∀ y, log_cubed_bound ((C.S y).base_valuation (g y)) = log_cubed_bound ((C.S C.root).base_valuation (g C.root)) ∧
      ∀ d, valuation_int_part ((C.S y).w d (g y)) = 0 := by
  haveI : Nonempty C.V := ⟨C.root⟩
  haveI := C.finite
  obtain ⟨monomial_product_foundations, integrality_result⟩ := Finite.exists_max (fun z => log_cubed_bound ((C.S z).base_valuation (g z)))
  have reduce_polynomial_identity_to_S : ∀ a b, (∃ d d', C.Edge ⟨a, d⟩ ⟨b, d'⟩) →
      (log_cubed_bound ((C.S a).base_valuation (g a)) = log_cubed_bound ((C.S monomial_product_foundations).base_valuation (g monomial_product_foundations)) ↔
        log_cubed_bound ((C.S b).base_valuation (g b)) = log_cubed_bound ((C.S monomial_product_foundations).base_valuation (g monomial_product_foundations))) := by
    rintro a b ⟨d, d', he⟩
    constructor
    · intro ha
      have hmax : ∀ z, log_cubed_bound ((C.S z).base_valuation (g z)) ≤ log_cubed_bound ((C.S a).base_valuation (g a)) := fun z => ha ▸ integrality_result z
      rw [(max_height_node_valuation_zero C g multi_index_state_construction h_edge_surj a hmax).2 d b d' he, ha]
    · intro hb
      have hmax : ∀ z, log_cubed_bound ((C.S z).base_valuation (g z)) ≤ log_cubed_bound ((C.S b).base_valuation (g b)) := fun z => hb ▸ integrality_result z
      rw [(max_height_node_valuation_zero C g multi_index_state_construction h_edge_surj b hmax).2 d' a d (C.symm _ _ he), hb]
  have bounded_integral_power_and_root : ∀ x, (log_cubed_bound ((C.S C.root).base_valuation (g C.root)) = log_cubed_bound ((C.S monomial_product_foundations).base_valuation (g monomial_product_foundations)) ↔
      log_cubed_bound ((C.S x).base_valuation (g x)) = log_cubed_bound ((C.S monomial_product_foundations).base_valuation (g monomial_product_foundations))) := by
    intro x
    induction C.conn x with
    | refl => exact Iff.rfl
    | tail _ hbc ih => exact ih.trans (reduce_polynomial_identity_to_S _ _ hbc)
  have hr := (bounded_integral_power_and_root monomial_product_foundations).mpr rfl
  intro y
  have hy := (bounded_integral_power_and_root y).mp hr
  refine ⟨hy.trans hr.symm, ?_⟩
  have hmax : ∀ z, log_cubed_bound ((C.S z).base_valuation (g z)) ≤ log_cubed_bound ((C.S y).base_valuation (g y)) := fun z => hy ▸ integrality_result z
  exact (max_height_node_valuation_zero C g multi_index_state_construction h_edge_surj y hmax).1

theorem height_mul_valuation_map_and_derivation_transfer {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp [log_cubed_bound]
  rfl

theorem valuation_int_part_multiplicative {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨b', rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  unfold valuation_int_part
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero,
    ← neg_add]
  rfl

theorem valuation_pow_additive_valuation_map_and_derivation_transfer {a : Γ} (ha : a ≠ 0) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  induction n with
  | zero => simp [log_cubed_bound]; rfl
  | succ n ih =>
    rw [pow_succ, height_mul_valuation_map_and_derivation_transfer (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem valuation_pow_additive {a : Γ} (ha : a ≠ 0) (n : ℕ) : valuation_int_part (a ^ n) = n * valuation_int_part a := by
  induction n with
  | zero => simp [valuation_int_part]; rfl
  | succ n ih =>
    rw [pow_succ, valuation_int_part_multiplicative (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem existence_of_minimal_element {X L : Γ} (hX : X ≠ 0) (hL : L ≠ 0) (h_log_height_nonneg_3 : valuation_int_part X = 0)
    (l_pos : valuation_int_part L = 0) : ∃ Θ : Γ, Θ ≠ 0 ∧ valuation_int_part Θ = 0 ∧ X = Θ ^ 28 * L ^ 98 ∧
      ∀ M : Γ, M ≠ 0 → valuation_int_part M = 0 → X ≤ M ^ 28 * L ^ 98 → Θ ≤ M := by
  set Θ : Γ := ((Multiplicative.ofAdd (toLex (((log_cubed_bound X - 98 * log_cubed_bound L) / 28 : ℝ), (0 : ℤ))) :
    Multiplicative (ℝ ×ₗ ℤ)) : Γ) with theta_def
  have hΘ : Θ ≠ 0 := WithZero.coe_ne_zero
  have defect_term_le_lam : log_cubed_bound Θ = (log_cubed_bound X - 98 * log_cubed_bound L) / 28 := by simp [theta_def, log_cubed_bound]
  have h_int_part_zero : valuation_int_part Θ = 0 := by simp [theta_def, valuation_int_part]
  have hP : ∀ M : Γ, M ≠ 0 → M ^ 28 * L ^ 98 ≠ 0 := fun M hM =>
    mul_ne_zero (pow_ne_zero _ hM) (pow_ne_zero _ hL)
  have hPl : ∀ M : Γ, M ≠ 0 → log_cubed_bound (M ^ 28 * L ^ 98) = 28 * log_cubed_bound M + 98 * log_cubed_bound L := fun M hM => by
    rw [height_mul_valuation_map_and_derivation_transfer (pow_ne_zero _ hM) (pow_ne_zero _ hL), valuation_pow_additive_valuation_map_and_derivation_transfer hM,
      valuation_pow_additive_valuation_map_and_derivation_transfer hL]
    push_cast
    ring
  refine ⟨Θ, hΘ, h_int_part_zero, ?_, fun M hM omega1_relation block_action_eq => ?_⟩
  · refine valuation_injective_on_gamma _ _ hX (hP Θ hΘ) ?_ ?_
    · rw [hPl Θ hΘ, defect_term_le_lam]; ring
    · rw [valuation_int_part_multiplicative (pow_ne_zero _ hΘ) (pow_ne_zero _ hL), valuation_pow_additive hΘ,
        valuation_pow_additive hL, h_int_part_zero, l_pos, h_log_height_nonneg_3]
      simp
  · apply valuation_map_and_derivation_transfer.valuation_map_injective_on_kernel hΘ hM h_int_part_zero omega1_relation
    have h := valuation_map_and_derivation_transfer.valuation_map_monotone_valuation_map_and_derivation_transfer hX block_action_eq
    rw [hPl M hM] at h
    rw [defect_term_le_lam]
    linarith

theorem main_existence_result_valuation_map_and_derivation_transfer : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    (∃ x d, min_pair_ratio ((C.S x).w d) u ≤ (C.S x).w d 2) →
    (∀ y, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S y).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S y).base_valuation u ∧
      ∀ d, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S y).w d) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → valuation_int_part L = 0 → (∀ y, (C.S y).base_valuation (lam D (sorted_index_map (C.S y).base_valuation u)) = L ∧
      ∀ d, (C.S y).w d (lam D (sorted_index_map ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ valuation_int_part Θ = 0 ∧ Θ ≤ (C.S C.root).base_valuation 2 ∧
      ∀ y, bounded_height_framework.valuation_dichotomy_main.total_rank_sum D (C.S y).base_valuation (C.S y).δ0 u = Θ ^ 28 * L ^ 98 := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C hx hz L hL h_covering_condition h_fderiv_dot
  obtain ⟨x, d, hxd⟩ := hx
  have hQ' := hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C
  obtain ⟨X, maps_to_approx⟩ := hQ'.1.1
  have hBA := one_d_propagation.derivation_valuation_nonzero_bound hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C x d
  have hX : X ≠ 0 := by rw [← maps_to_approx x]; exact hBA.2
  have h_log_height_nonneg_3 : valuation_int_part X = 0 := by
    have hodd : valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S x).w d) ((C.S x).δ d) u) = 0 := hQ'.1.2 x |>.1 d
    rw [← maps_to_approx x, ← hBA.1]; exact hodd
  obtain ⟨Θ, hΘ, h_int_part_zero, defect_bound_3, exists_orthogonal_nilpotent_element⟩ := existence_of_minimal_element hX hL h_log_height_nonneg_3 h_covering_condition
  have htwo := one_d_propagation.sth_weight_two_eq_dir_weight_two (C.S x) d
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have aeval_homogeneous_scaling_span_integrality_transcendence : (C.S x).w d 2 < 1 := by
    rw [htwo]; simpa using (C.S x).small
  have hBC := (one_d_propagation.bound_under_permutation hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C x d).1
  have hH := (main_valuation_bound_theorem_valuation_map_and_derivation_transfer hG K F D u sub_equiv_inductive_4 ((C.S x).w d) ((C.S x).δ d) (C.q x d) aeval_homogeneous_scaling_span_integrality_transcendence
    ((C.S x).ap d) (C.frob x d) hBC ((hz x).2 d)).2.2.2
  rw [(h_fderiv_dot x).2 d, hBA.1, maps_to_approx x] at hH
  have hle : X ≤ ((C.S C.root).base_valuation 2) ^ 28 * L ^ 98 := by
    refine hH.trans (mul_le_mul_left (pow_le_pow_left' ?_ 28) _)
    rw [uniform_valuation_on_graph u C C.root x, ← htwo]
    exact hxd
  refine ⟨Θ, hΘ, h_int_part_zero, exists_orthogonal_nilpotent_element _ ((Valuation.ne_zero_iff _).mpr h2) ((C.S C.root).valuation_int_zero 2) hle,
    fun y => ?_⟩
  rw [maps_to_approx y, defect_bound_3]

theorem valuation_preserved_by_transform {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)], min_pair_ratio w b = min_pair_ratio w u := by
  have hl := one_d_propagation.val_ordering w u
  have hs : min_pair_ratio w (sorted_index_map w u) = min_pair_ratio w u := by
    unfold min_pair_ratio
    rw [one_d_propagation.max_valuation_invariant, max_eq_right hl.1, max_eq_right hl.2,
      one_d_propagation.valuation_of_min_pair_01, one_d_propagation.valuation_of_min_pair_23]
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hs
  · rw [← hs]
    unfold min_pair_ratio
    rw [one_d_propagation.max_valuation_swap_invariant]
    show min (max (w (sorted_index_map w u 2)) (w (sorted_index_map w u 3))) (max (w (sorted_index_map w u 0)) (w (sorted_index_map w u 1))) /
      norm_sup w (sorted_index_map w u) = _
    rw [min_comm]

theorem valuation_case_split_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0)
    (hsum : ∑ i, b i = 0) (height_zero_one_bound : w (b 0) ≤ w (b 1)) (h23 : w (b 2) ≤ w (b 3))
    (h3 : w (b 3) = norm_sup w b) (hs : w (b 0 + b 1) < norm_sup w b) (hnn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w b < bounded_height_framework.valuation_dichotomy_main.pair_sup D w b)
    (hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D w b = w (b 1 / b 3 * lam D b ^ 7))
    (analytic_approx : ¬ witt_congruence_pair D w b → bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ b = (min_pair_ratio w b * bounded_height_framework.valuation_dichotomy_main.pair_sup D w b) ^ 14)
    (iterated_tower_bounds_2 : witt_congruence_pair D w b → bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ b = (min_pair_ratio w b * bounded_height_framework.valuation_dichotomy_main.pair_sup D w b) ^ 6 * bounded_height_framework.valuation_dichotomy_main.case_bound D w δ b ^ 8) :
    if w (b 0 + b 1) < w (b 1) then
      bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ b * w (b 1 / b 3) ^ 28 = w (b 1 * sum_ratio_term D δ b / lam D b) ^ 56 * w (lam D b) ^ 98
    else bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ b = w (b 1 / b 3) ^ 28 * w (lam D b) ^ 98 := by
  have eval2_homogeneous_scaling_compatible_embedding_lifting := one_d_propagation.eq_val_ratio w height_zero_one_bound h23 h3
  have h_last_intro_2 : witt_congruence_pair D w b ↔ w (b 0 + b 1) < w (b 1) :=
    ⟨fun h => h.2.1, fun h => ⟨hnn, h, h3 ▸ hs⟩⟩
  split_ifs with hc
  · rw [iterated_tower_bounds_2 (h_last_intro_2.2 hc), eval2_homogeneous_scaling_compatible_embedding_lifting, hep]
    have h_upper_unipotent_apply : w (b 0) = w (b 1) := by
      refine le_antisymm height_zero_one_bound (not_lt.1 fun h => ?_)
      rw [Valuation.map_add_eq_of_lt_right w h] at hc
      exact lt_irrefl _ hc
    have h_log_sum_two_three := one_d_propagation.val_b2_eq_b3_from_sum w hsum h23 h3 hs
    have hjs : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ b = w (b 1 * b 1 * b 3 * b 3 * sum_ratio_term D δ b ^ 7 * b 3 ^ 3) := by
      unfold bounded_height_framework.valuation_dichotomy_main.case_bound
      rw [if_pos (h_last_intro_2.2 hc), Fin.prod_univ_four, ← h3]
      simp only [Valuation.map_mul, Valuation.map_pow, h_upper_unipotent_apply, h_log_sum_two_three]
    rw [hjs]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    field_simp [hb 3]
  · have hn : ¬ witt_congruence_pair D w b := fun h => hc (h_last_intro_2.1 h)
    rw [analytic_approx hn, eval2_homogeneous_scaling_compatible_embedding_lifting, hep]
    simp only [← Valuation.map_mul, ← Valuation.map_pow]
    congr 1
    ring


theorem valuation_bound_and_identity : bounded_by_power_set → type_c fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), one_condition_def D w δ q u L Θ → w (u 0 + u 1) < norm_sup w u ∧
    ∀ b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)], w (b 3) = norm_sup w b → Θ ≤ w (b 1 / b 3) ∧
      if w (b 0 + b 1) < w (b 1) then w (b 1 * sum_ratio_term D δ b / lam D b) ^ 2 = Θ * w (b 1 / b 3)
      else w (b 1 / b 3) = Θ := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h
  obtain ⟨h2, hap, h_coeff_product, ideal_restriction_norm_bound, -, hnn, h_l_zero, hL, -, h_matrix_eq, hΘ, -, mf_height_exponent_bound⟩ := id h
  have kernel_nonzero_3 := hu.ne
  have T := hG.1.2.2.2.2.2 K F D u hu w δ q h2 hap h_coeff_product ideal_restriction_norm_bound hnn
  have hH := main_valuation_bound_theorem_valuation_map_and_derivation_transfer hG K F D u hu w δ q h2 hap h_coeff_product ideal_restriction_norm_bound hnn
  have hsy := (hG.1.2.1 K F D u hu w δ q h2 hap h_coeff_product).2.1
  have hle := one_d_propagation.valuation_entry_le_max w u
  have hnA : norm_sup w u ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (kernel_nonzero_3 0))) (hle 0))
  have hs : w (u 0 + u 1) < norm_sup w u := by
    by_cases hN : witt_congruence_pair D w u
    · exact lt_of_lt_of_le hN.2.1 (hle 1)
    · have eval2_homogeneous_scaling_compatible_embedding_lifting := (T.2.1 hN).1
      unfold min_pair_ratio at eval2_homogeneous_scaling_compatible_embedding_lifting
      rw [div_lt_iff₀ (zero_lt_iff.2 hnA), one_mul] at eval2_homogeneous_scaling_compatible_embedding_lifting
      rcases min_lt_iff.1 eval2_homogeneous_scaling_compatible_embedding_lifting with height_zero_one_bound | h23
      · exact lt_of_le_of_lt (w.map_add _ _) height_zero_one_bound
      · have e : u 0 + u 1 = -(u 2 + u 3) := by
          have := hu.eq
          rw [Fin.sum_univ_four] at this
          linear_combination this
        rw [e, Valuation.map_neg]
        exact lt_of_le_of_lt (w.map_add _ _) h23
  have h_div_pow_coeff : Θ ≤ min_pair_ratio w u := by
    have h_log_le_sub_one : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
    have hR := hH.2.2.2
    rw [h_matrix_eq, h_l_zero] at hR
    have h_is_integral_8 : Θ ^ 28 ≤ min_pair_ratio w u ^ 28 := by
      by_contra hlt
      push_neg at hlt
      exact absurd hR (not_le.2 (mul_lt_mul_of_pos_right hlt (zero_lt_iff.2 h_log_le_sub_one)))
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h_is_integral_8
  have hl := one_d_propagation.val_ordering w u
  have add_order_eq_n : ∀ b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)], w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hl
    · exact ⟨hl.2, hl.1⟩
  have derivation_vanishing_2 : ∀ b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)], w (b 3) = norm_sup w b → w (b 1 / b 3) = min_pair_ratio w u :=
    fun b hb h3 => by
      rw [← one_d_propagation.eq_val_ratio w (add_order_eq_n b hb).1 (add_order_eq_n b hb).2 h3,
        valuation_preserved_by_transform w u b hb]
  have h_log_house_bound_4 : ∀ b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)], w (lam D b) = L := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact h_l_zero
    · exact (one_d_propagation.valuation_invariant_under_lam D w _).trans h_l_zero
  have l_pos : w (lam D (sorted_index_map w u)) ≠ 0 := h_l_zero ▸ hL
  refine ⟨hs, fun b main_result_assembled_ultrametric_germ_davenport h3 => ?_⟩
  have hc1 : Θ ≤ w (b 1 / b 3) := (derivation_vanishing_2 b main_result_assembled_ultrametric_germ_davenport h3).symm ▸ h_div_pow_coeff
  refine ⟨hc1, ?_⟩
  have davenport_bound := derivation_vanishing_2 b main_result_assembled_ultrametric_germ_davenport h3
  have hlb := h_log_house_bound_4 b main_result_assembled_ultrametric_germ_davenport
  have davenport_result := add_order_eq_n b main_result_assembled_ultrametric_germ_davenport
  have main_result_assembled : b = sorted_index_map w u ∨ b = swap_last_two (sorted_index_map w u) := by simpa using main_result_assembled_ultrametric_germ_davenport
  obtain ⟨σ, h_sigma_bound_2, quadratic_form_bound_by_rank, h_dot_product_nonneg_2⟩ : ∃ σ : Perm (Fin 4), b = u ∘ σ ∧
      w (b 0 + b 1) < norm_sup w u ∧ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w b = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
    rcases main_result_assembled with h | h <;> rw [h]
    · exact ⟨_, one_d_propagation.is_conditional_swap w u,
        by rw [one_d_propagation.sum_preserved]; exact hs,
        one_d_propagation.invariance_valuation_injectivity_and_permutation_symmetry_3 D w kernel_nonzero_3⟩
    · have hss : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (sorted_index_map w u) := by
        rw [one_d_propagation.is_conditional_swap]; exact one_d_propagation.nonarchimedean_4perm_invariance_v2 hu _
      have e : swap_last_two (sorted_index_map w u) 0 + swap_last_two (sorted_index_map w u) 1 = -(sorted_index_map w u 0 + sorted_index_map w u 1) := by
        have := hss.eq
        rw [Fin.sum_univ_four] at this
        show sorted_index_map w u 2 + sorted_index_map w u 3 = _
        linear_combination this
      obtain ⟨π, hπ⟩ : ∃ π : Perm (Fin 4), sorted_index_map w u = u ∘ π :=
        ⟨_, one_d_propagation.is_conditional_swap w u⟩
      refine ⟨π * (swap 0 2 * swap 1 3), by rw [one_d_propagation.is_swap_composition_valuation_injectivity_and_permutation_symmetry, hπ]; rfl,
        ?_, ?_⟩
      · rw [e, Valuation.map_neg, one_d_propagation.sum_preserved]; exact hs
      · rw [one_d_propagation.invariance_valuation_injectivity_and_permutation_symmetry_2, one_d_propagation.invariance_valuation_injectivity_and_permutation_symmetry_3 D w kernel_nonzero_3]
  subst h_sigma_bound_2
  have hbs : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) := one_d_propagation.nonarchimedean_4perm_invariance_v2 hu σ
  have h_norm_bound_12 : main_arithmetic_geometry_results D w δ q (u ∘ σ) := one_d_propagation.relation_4perm_invariance hsy ideal_restriction_norm_bound σ
  have hnn' : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ σ) := by
    rw [h_dot_product_nonneg_2, one_d_propagation.perm_invariance_valuation_injectivity_and_permutation_symmetry]; exact hnn
  have T' := hG.1.2.2.2.2.2 K F D (u ∘ σ) hbs w δ q h2 hap h_coeff_product h_norm_bound_12 hnn'
  have hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ σ) = w ((u ∘ σ) 1 / (u ∘ σ) 3 * lam D (u ∘ σ) ^ 7) := by
    rw [one_d_propagation.perm_invariance_valuation_injectivity_and_permutation_symmetry, hH.2.2.1, Valuation.map_mul, Valuation.map_pow, hlb,
      davenport_bound, h_l_zero]
  have hr := valuation_case_split_identity D w δ hbs.ne hbs.eq davenport_result.1 davenport_result.2 h3
    (by rw [one_d_propagation.valuation_4perm_symmetry]; exact quadratic_form_bound_by_rank) hnn' hep (fun h => (T'.2.1 h).2)
    (fun h => (T'.2.2 h).1)
  rw [hsy σ, h_matrix_eq, hlb] at hr
  have hX : w ((u ∘ σ) 1 / (u ∘ σ) 3) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hΘ) hc1)
  have h_l_pow_ne_zero : L ^ 98 ≠ 0 := pow_ne_zero 98 hL
  have h_is_integral_8 : (28 : ℕ) ≠ 0 := by norm_num
  by_cases hc : w ((u ∘ σ) 0 + (u ∘ σ) 1) < w ((u ∘ σ) 1)
  · rw [if_pos hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' h_is_integral_8).1 ?_
    apply mul_right_cancel₀ h_l_pow_ne_zero
    rw [← pow_mul, mul_pow, ← hr]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg hc] at hr ⊢
    refine (pow_left_inj₀ zero_le' zero_le' h_is_integral_8).1 ?_
    apply mul_right_cancel₀ h_l_pow_ne_zero
    rw [← hr]

theorem valuation_sum_bound_valuation_map_and_derivation_transfer {F : Type} [Field F] (w : Valuation F Γ) {X E A1 A2 coeff_map_ideal_image homogeneous_ideal_membership etale_subring_valuation : F}
    {M : Γ} (h : X = E - A1 - A2 - coeff_map_ideal_image - homogeneous_ideal_membership - etale_subring_valuation) (hE : w E ≤ M) (h1 : w A1 ≤ M)
    (h2 : w A2 ≤ M) (h3 : w coeff_map_ideal_image ≤ M) (h4 : w homogeneous_ideal_membership ≤ M) (h5 : w etale_subring_valuation ≤ M) : w X ≤ M := by
  rw [h]
  exact w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le (w.map_sub_le hE h1) h2) h3) h4) h5

theorem square_max_inequality {a x y : Γ} (h : a ≤ max x y) : a ^ 2 ≤ max (x ^ 2) (y ^ 2) := by
  rcases le_max_iff.1 h with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h 2)
  · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h 2)

theorem quadratic_form_expansion_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (s : Fin 4 → F) {a0 a1 a3 : F} (e0 : s 0 = a0) (e1 : s 1 = a1) (ratio_bilinear_derivation_difference : s 3 = a3)
    (hU : -a1 / a3 ≠ 0) (hB : (a0 + a1) / a3 ≠ 0) (h1B : 1 + (a0 + a1) / a3 ≠ 0) :
    normalized_cross_term D δ q s * (1 + (a0 + a1) / a3) ^ 2 =
      ((a0 + a1) / a3 * delta_symbol_half D δ (-a1 / a3) ((a0 + a1) / a3)) ^ 2 +
      q (-a1 / a3) / (-a1 / a3) ^ 2 * ((a0 + a1) / a3 * derivative_ratio_valuation_dichotomy_main D ((a0 + a1) / a3)) ^ 2 +
      q ((a0 + a1) / a3) * derivative_ratio_valuation_dichotomy_main D (-a1 / a3) ^ 2 +
      (a0 + a1) / a3 * derivative_ratio_valuation_dichotomy_main D (-a1 / a3) * ((a0 + a1) / a3 * derivative_ratio_valuation_dichotomy_main D ((a0 + a1) / a3)) +
      derivative_ratio_valuation_dichotomy_main D (-a1 / a3) * ((a0 + a1) / a3 * derivative_ratio_valuation_dichotomy_main D ((a0 + a1) / a3)) -
      (a0 + a1) / a3 * derivative_ratio_valuation_dichotomy_main D (-a1 / a3) ^ 2 := by
  subst e0 e1 ratio_bilinear_derivation_difference
  show (_ / _) * _ = _
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1B)]
  generalize (s 0 + s 1) / s 3 = B at hB ⊢
  generalize -s 1 / s 3 = U at hU ⊢
  unfold submodule_x
  field_simp
  ring

theorem negation_symmetry_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (y : F) : derivative_ratio_valuation_dichotomy_main D (-y) = derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main; rw [map_neg, neg_div_neg_eq]

theorem antisymmetry_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g k : F) : delta_symbol_half D δ g k = -delta_symbol_half D δ k g := by
  unfold delta_symbol_half; rw [one_d_propagation.symbol_antisymmetry D δ g k]; ring

theorem product_subadditivity_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : approximation_sequence 2 w δ) (exists_lift_with_decomposition : w 2 ≠ 0)
    {g1 g2 k : F} (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (delta_symbol_half D δ (g1 * g2) k - delta_symbol_half D δ g1 k - delta_symbol_half D δ g2 k) ≤ w (derivative_ratio_valuation_dichotomy_main D k) := by
  have e : delta_symbol_half D δ (g1 * g2) k - delta_symbol_half D δ g1 k - delta_symbol_half D δ g2 k =
      (symbol D δ (g1 * g2) k - symbol D δ g1 k - symbol D δ g2 k) / 2 := by unfold delta_symbol_half; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_lift_with_decomposition)]
  calc _ ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D k) := one_d_propagation.symbol_product_levinson_bound D h h1 h2 hk
    _ = w (derivative_ratio_valuation_dichotomy_main D k) * w 2 := mul_comm _ _

theorem product_subadditivity_swapped {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : approximation_sequence 2 w δ) (exists_lift_with_decomposition : w 2 ≠ 0)
    {g1 g2 k : F} (h1 : g1 ≠ 0) (h2 : g2 ≠ 0) (hk : k ≠ 0) :
    w (delta_symbol_half D δ k (g1 * g2) - delta_symbol_half D δ k g1 - delta_symbol_half D δ k g2) ≤ w (derivative_ratio_valuation_dichotomy_main D k) := by
  rw [antisymmetry_valuation_map_and_derivation_transfer D δ k (g1 * g2), antisymmetry_valuation_map_and_derivation_transfer D δ k g1,
    antisymmetry_valuation_map_and_derivation_transfer D δ k g2]
  have e : -delta_symbol_half D δ (g1 * g2) k - -delta_symbol_half D δ g1 k - -delta_symbol_half D δ g2 k =
      -(delta_symbol_half D δ (g1 * g2) k - delta_symbol_half D δ g1 k - delta_symbol_half D δ g2 k) := by ring
  rw [e, Valuation.map_neg]
  exact product_subadditivity_2 D h exists_lift_with_decomposition h1 h2 hk

theorem unit_bound_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : approximation_sequence 2 w δ) (exists_lift_with_decomposition : w 2 ≠ 0)
    (k : F) : w (delta_symbol_half D δ 1 k) ≤ w (derivative_ratio_valuation_dichotomy_main D k) := by
  unfold delta_symbol_half
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_lift_with_decomposition)]
  calc _ ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D k) := one_d_propagation.symbol_one_levinson_bound D h k
    _ = w (derivative_ratio_valuation_dichotomy_main D k) * w 2 := mul_comm _ _

theorem valuation_bound_neg_unit {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : approximation_sequence 2 w δ) (exists_lift_with_decomposition : w 2 ≠ 0)
    {k : F} (hk : k ≠ 0) : w (delta_symbol_half D δ (-1) k) ≤ w (derivative_ratio_valuation_dichotomy_main D k) := by
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := fun h0 => exists_lift_with_decomposition (by rw [h0, map_zero])
  have a := h.add 1 (-1)
  simp only [add_neg_cancel, map_one, Valuation.map_neg, max_self, mul_one, Nat.cast_ofNat] at a
  rw [one_d_propagation.approximate_derivation_sends_zero_to_zero h] at a
  have wd : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact a) (one_d_propagation.additive_map_one_valuation_bound h)
  have e : delta_symbol_half D δ (-1) k = -δ (-1) * derivative_ratio_valuation_dichotomy_main D k / 2 := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    rw [map_neg, Derivation.map_one_eq_zero]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_lift_with_decomposition), map_mul, Valuation.map_neg]
  calc w (δ (-1)) * w (derivative_ratio_valuation_dichotomy_main D k) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D k) := mul_le_mul' wd le_rfl
    _ = w (derivative_ratio_valuation_dichotomy_main D k) * w 2 := mul_comm _ _

theorem valuation_bound_difference_neg {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : approximation_sequence 2 w δ) (exists_lift_with_decomposition : w 2 ≠ 0)
    {y k : F} (hy : y ≠ 0) (hk : k ≠ 0) : w (delta_symbol_half D δ (-y) k - delta_symbol_half D δ y k) ≤ w (derivative_ratio_valuation_dichotomy_main D k) := by
  have a := product_subadditivity_2 D h exists_lift_with_decomposition (neg_ne_zero.2 one_ne_zero) hy hk
  rw [neg_one_mul] at a
  have e : delta_symbol_half D δ (-y) k - delta_symbol_half D δ y k =
      (delta_symbol_half D δ (-y) k - delta_symbol_half D δ (-1) k - delta_symbol_half D δ y k) + delta_symbol_half D δ (-1) k := by ring
  rw [e]
  exact w.map_add_le a (valuation_bound_neg_unit D h exists_lift_with_decomposition hk)

theorem valuation_bound_sum_reciprocal {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : approximation_sequence 2 w δ) (exists_lift_with_decomposition : w 2 ≠ 0)
    {x k : F} (hx : x ≠ 0) (hk : k ≠ 0) :
    w (delta_symbol_half D δ x k + delta_symbol_half D δ (1 / x) k) ≤ w (derivative_ratio_valuation_dichotomy_main D k) := by
  have a := product_subadditivity_2 D h exists_lift_with_decomposition hx (one_div_ne_zero hx) hk
  rw [mul_one_div_cancel hx] at a
  have e : delta_symbol_half D δ x k + delta_symbol_half D δ (1 / x) k =
      delta_symbol_half D δ 1 k - (delta_symbol_half D δ 1 k - delta_symbol_half D δ x k - delta_symbol_half D δ (1 / x) k) := by ring
  rw [e]
  exact w.map_sub_le (unit_bound_valuation_map_and_derivation_transfer D h exists_lift_with_decomposition k) a

theorem derivation_ratio_identity_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0) :
    (b 0 + b 1) / b 3 * derivative_ratio_valuation_dichotomy_main D ((b 0 + b 1) / b 3) - (b 0 + b 1) / b 3 * derivative_ratio_valuation_dichotomy_main D (-b 1 / b 3) =
      b 1 / b 3 * (b 0 / b 1 * derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  rw [neg_div, negation_symmetry_valuation_map_and_derivation_transfer, one_d_propagation.derivation_valuation_div D hs0 h3,
    one_d_propagation.derivation_valuation_div D h1 h3, one_d_propagation.derivation_valuation_div D h0 h1]
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_add]
  field_simp
  ring

theorem derivation_sum_zero_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0)
    (hsum : b 0 + b 1 + b 2 + b 3 = 0) :
    (b 2 + b 3) / b 1 * derivative_ratio_valuation_dichotomy_main D ((b 2 + b 3) / b 1) = -(b 0 / b 1 * derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) := by
  have h0 := hb 0; have h1 := hb 1
  have e : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  rw [e, neg_div, negation_symmetry_valuation_map_and_derivation_transfer, one_d_propagation.derivation_valuation_div D hs0 h1,
    one_d_propagation.derivation_valuation_div D h0 h1]
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_add]
  field_simp
  ring

theorem valuation_bound_sum_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (norm_bound_via_real_span : approximation_sequence 2 w δ) (exists_lift_with_decomposition : w 2 ≠ 0) {b : Fin 4 → F}
    (hb : ∀ i, b i ≠ 0) (hs0 : b 0 + b 1 ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0) :
    w ((b 2 + b 3) / b 1 * delta_symbol_half D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) -
      b 1 * sum_ratio_term D δ b / (b 1 / b 3)) ≤
      max (w ((b 2 + b 3) / b 1 * derivative_ratio_valuation_dichotomy_main D ((b 2 + b 3) / b 1)))
        (w ((b 2 + b 3) / b 1) * w (derivative_ratio_valuation_dichotomy_main D (b 1 / b 3))) := by
  have h0 := hb 0; have h1 := hb 1; have h3 := hb 3
  have b_sum_neg : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  have etale_lifting_3 : (b 2 + b 3) / b 1 ≠ 0 := by rw [b_sum_neg]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have nat_equiv_unit_finsupp : -b 3 / b 1 = -(1 / (b 1 / b 3)) := by field_simp
  have eB : (b 0 + b 1) / b 3 = -(b 1 / b 3) * ((b 2 + b 3) / b 1) := by
    rw [b_sum_neg]; field_simp
  have ratio_term_eq : b 1 * sum_ratio_term D δ b / (b 1 / b 3) =
      -((b 2 + b 3) / b 1) * delta_symbol_half D δ (b 1 / b 3) ((b 0 + b 1) / b 3) := by
    unfold sum_ratio_term; rw [b_sum_neg]; field_simp
  have aeval_ring_hom_transcendence_composite_result := valuation_bound_difference_neg D norm_bound_via_real_span exists_lift_with_decomposition (one_div_ne_zero hx) etale_lifting_3
  have j_cusp_form_discriminant_decay := valuation_bound_sum_reciprocal D norm_bound_via_real_span exists_lift_with_decomposition hx etale_lifting_3
  have h_subadditivity := product_subadditivity_swapped D norm_bound_via_real_span exists_lift_with_decomposition (neg_ne_zero.2 hx) etale_lifting_3 hx
  have h_val_bound_10 := valuation_bound_difference_neg D norm_bound_via_real_span exists_lift_with_decomposition hx hx
  have homogeneous_component_id : delta_symbol_half D δ (b 1 / b 3) (b 1 / b 3) = 0 := by
    unfold delta_symbol_half; rw [one_d_propagation.symbol_vanishing_diagonal]; simp
  rw [homogeneous_component_id, sub_zero] at h_val_bound_10
  have pair_antisymm : delta_symbol_half D δ (b 1 / b 3) (-(b 1 / b 3)) = -delta_symbol_half D δ (-(b 1 / b 3)) (b 1 / b 3) :=
    antisymmetry_valuation_map_and_derivation_transfer D δ _ _
  set M := max (w (derivative_ratio_valuation_dichotomy_main D ((b 2 + b 3) / b 1))) (w (derivative_ratio_valuation_dichotomy_main D (b 1 / b 3))) with hM
  have hsum' : w (delta_symbol_half D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) +
      delta_symbol_half D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) ≤ M := by
    rw [nat_equiv_unit_finsupp, eB]
    have e : delta_symbol_half D δ (-(1 / (b 1 / b 3))) ((b 2 + b 3) / b 1) +
        delta_symbol_half D δ (b 1 / b 3) (-(b 1 / b 3) * ((b 2 + b 3) / b 1)) =
        (delta_symbol_half D δ (-(1 / (b 1 / b 3))) ((b 2 + b 3) / b 1) -
          delta_symbol_half D δ (1 / (b 1 / b 3)) ((b 2 + b 3) / b 1)) +
        (delta_symbol_half D δ (b 1 / b 3) ((b 2 + b 3) / b 1) + delta_symbol_half D δ (1 / (b 1 / b 3)) ((b 2 + b 3) / b 1)) +
        (delta_symbol_half D δ (b 1 / b 3) (-(b 1 / b 3) * ((b 2 + b 3) / b 1)) -
          delta_symbol_half D δ (b 1 / b 3) (-(b 1 / b 3)) - delta_symbol_half D δ (b 1 / b 3) ((b 2 + b 3) / b 1)) -
        delta_symbol_half D δ (-(b 1 / b 3)) (b 1 / b 3) := by
      rw [pair_antisymm]; ring
    rw [e]
    refine w.map_sub_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
    · exact aeval_ring_hom_transcendence_composite_result.trans (le_max_left _ _)
    · exact j_cusp_form_discriminant_decay.trans (le_max_left _ _)
    · exact h_subadditivity.trans (le_max_right _ _)
    · exact h_val_bound_10.trans (le_max_right _ _)
  have e : (b 2 + b 3) / b 1 * delta_symbol_half D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) -
      b 1 * sum_ratio_term D δ b / (b 1 / b 3) = (b 2 + b 3) / b 1 * (delta_symbol_half D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) +
        delta_symbol_half D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) := by
    rw [ratio_term_eq]; ring
  rw [e, map_mul]
  rcases le_max_iff.1 hsum' with h | h
  · refine le_max_of_le_left ?_
    rw [map_mul]; exact mul_le_mul' le_rfl h
  · exact le_max_of_le_right (mul_le_mul' le_rfl h)

theorem abstract_seventh_power_bound_valuation_map_and_derivation_transfer_2 {L lift_modular f mu Θ H0 H2 eisenstein_lambert_series majorant_and_smoothness hensel_lift_main G power_bound_property : Γ} (hL : L ≠ 0) (rational_in_zmultiples_implies_zero : f ≠ 0)
    (hf1 : f < 1) (hT : lift_modular < L) (h_mu_bound_2 : mu ≤ 1) (h_v_mu_nonneg : mu ≠ 0)
    (hG : (mu * G) ^ 2 = Θ * mu * L ^ 2)
    (hJ2 : majorant_and_smoothness ≤ max (G ^ 2) (max (lift_modular ^ 2) ((f * L) ^ 2)))
    (doubled_fin : f * L ^ 2 ≤ max H2 (max majorant_and_smoothness (max (lift_modular ^ 2) (max (f ^ 2 * L ^ 2)
      (max (f * L * lift_modular) (L * lift_modular))))))
    (h_sum_le_height : hensel_lift_main ≤ max (mu * f * L) (mu * lift_modular)) (j_squared_eq_neg_one : eisenstein_lambert_series ≤ max ((mu * G) ^ 2) (hensel_lift_main ^ 2))
    (combined_index_type_admissible_pair_data_bundle : L * (mu * lift_modular) ≤ max H0 (max eisenstein_lambert_series (max (hensel_lift_main ^ 2) (max ((mu * f) ^ 2 * L ^ 2)
      (mu * f * L * hensel_lift_main)))))
    (valuation_bound_submodule : H0 ^ 7 ≤ power_bound_property * (L ^ 2) ^ 7 * mu ^ 4) (N2 : mu ^ 4 * H2 ^ 7 ≤ power_bound_property * (L ^ 2) ^ 7) :
    (mu * f) ^ 7 ≤ max power_bound_property (Θ ^ 7) := by
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have h_valuation_transfer_2 : (L ^ 2) ^ 7 ≠ 0 := pow_ne_zero 7 hL2
  have hmf : mu * f ≤ f := mul_le_of_le_one_left' h_mu_bound_2
  have h_mu_f_lt_one : mu * f < 1 := lt_of_le_of_lt hmf hf1
  have h_power_bound_4 : mu * f ≤ Θ → (mu * f) ^ 7 ≤ max power_bound_property (Θ ^ 7) := fun h =>
    le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)
  have h_mu_f_le_theta : f * L ^ 2 ≤ G ^ 2 → mu * f ≤ Θ := by
    intro h
    have h' : (mu * f) * (mu * L ^ 2) ≤ Θ * (mu * L ^ 2) := by
      calc (mu * f) * (mu * L ^ 2) = mu ^ 2 * (f * L ^ 2) := by rw [sq mu]; ac_rfl
        _ ≤ mu ^ 2 * G ^ 2 := by gcongr
        _ = (mu * G) ^ 2 := (mul_pow mu G 2).symm
        _ = Θ * (mu * L ^ 2) := by rw [hG, mul_assoc]
    exact le_of_mul_le_mul_right h' (zero_lt_iff.2 (mul_ne_zero h_v_mu_nonneg hL2))
  have transitive_from_structure : f * L ^ 2 ≤ H2 ∨ f * L ^ 2 ≤ G ^ 2 ∨ f * L ^ 2 ≤ L * lift_modular := by
    have option_condition : f ^ 2 * L ^ 2 < f * L ^ 2 := by
      have : f ^ 2 < f := by
        calc f ^ 2 = f * f := sq f
          _ < f * 1 := mul_lt_mul_of_pos_left hf1 (zero_lt_iff.2 rational_in_zmultiples_implies_zero)
          _ = f := mul_one f
      exact mul_lt_mul_of_pos_right this (zero_lt_iff.2 hL2)
    have lift_modular_sq_bound : lift_modular ^ 2 ≤ L * lift_modular := by
      calc lift_modular ^ 2 = lift_modular * lift_modular := sq lift_modular
        _ ≤ L * lift_modular := mul_le_mul' hT.le le_rfl
    have h_mul_le_right_2 : f * L * lift_modular ≤ L * lift_modular := by
      rw [mul_assoc]; exact mul_le_of_le_one_left' hf1.le
    have key : f * L ^ 2 ≤ max (max H2 (max (G ^ 2) (L * lift_modular))) (f ^ 2 * L ^ 2) := by
      refine doubled_fin.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine hJ2.trans (max_le ?_ (max_le ?_ ?_))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right lift_modular_sq_bound))
        · rw [mul_pow]; exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right lift_modular_sq_bound))
      · exact le_max_right _ _
      · exact le_max_of_le_left (le_max_of_le_right (le_max_of_le_right h_mul_le_right_2))
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
    rcases le_max_iff.1 key with h | h
    · rcases le_max_iff.1 h with h | h
      · exact Or.inl h
      · rcases le_max_iff.1 h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
    · exact absurd (lt_of_le_of_lt h option_condition) (lt_irrefl _)
  have step_at : lift_modular ≠ 0 →
      L * (mu * lift_modular) ≤ max H0 (max ((mu * G) ^ 2) ((mu * f) ^ 2 * L ^ 2)) := by
    intro valuation_subring_integral_2
    have h_applied_3 : mu * lift_modular ≠ 0 := mul_ne_zero h_v_mu_nonneg valuation_subring_integral_2
    have l_mu_ne_zero : L * (mu * lift_modular) ≠ 0 := mul_ne_zero hL h_applied_3
    have g23_has_valuation_one : (mu * lift_modular) ^ 2 < L * (mu * lift_modular) := by
      calc (mu * lift_modular) ^ 2 = (mu * lift_modular) * (mu * lift_modular) := sq _
        _ < (mu * lift_modular) * L := mul_lt_mul_of_pos_left
            (lt_of_le_of_lt (mul_le_of_le_one_left' h_mu_bound_2) hT) (zero_lt_iff.2 h_applied_3)
        _ = L * (mu * lift_modular) := mul_comm _ _
    have product_le_exponential : mu * f * L * (mu * lift_modular) < L * (mu * lift_modular) := by
      calc mu * f * L * (mu * lift_modular) = (mu * f) * (L * (mu * lift_modular)) := by ac_rfl
        _ < 1 * (L * (mu * lift_modular)) := mul_lt_mul_of_pos_right h_mu_f_lt_one (zero_lt_iff.2 l_mu_ne_zero)
        _ = L * (mu * lift_modular) := one_mul _
    have hW : max ((mu * lift_modular) ^ 2) (mu * f * L * (mu * lift_modular)) < L * (mu * lift_modular) := max_lt g23_has_valuation_one product_le_exponential
    have card_product_le_bound : (mu * f * L) ^ 2 = (mu * f) ^ 2 * L ^ 2 := mul_pow _ _ 2
    have matrix_lie_algebra_image_characterization : hensel_lift_main ^ 2 ≤ max ((mu * f) ^ 2 * L ^ 2) ((mu * lift_modular) ^ 2) := by
      rw [← card_product_le_bound]; exact square_max_inequality h_sum_le_height
    have bounded_by_one_identity : mu * f * L * hensel_lift_main ≤ max ((mu * f) ^ 2 * L ^ 2) (mu * f * L * (mu * lift_modular)) := by
      rcases le_max_iff.1 h_sum_le_height with h | h
      · refine le_max_of_le_left ?_
        calc mu * f * L * hensel_lift_main ≤ mu * f * L * (mu * f * L) := mul_le_mul' le_rfl h
          _ = (mu * f * L) ^ 2 := (sq _).symm
          _ = _ := card_product_le_bound
      · exact le_max_of_le_right (mul_le_mul' le_rfl h)
    have key : L * (mu * lift_modular) ≤ max (max H0 (max ((mu * G) ^ 2) ((mu * f) ^ 2 * L ^ 2)))
        (max ((mu * lift_modular) ^ 2) (mu * f * L * (mu * lift_modular))) := by
      refine combined_index_type_admissible_pair_data_bundle.trans (max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_))))
      · exact le_max_of_le_left (le_max_left _ _)
      · refine j_squared_eq_neg_one.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
        · refine matrix_lie_algebra_image_characterization.trans (max_le ?_ ?_)
          · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
          · exact le_max_of_le_right (le_max_left _ _)
      · refine matrix_lie_algebra_image_characterization.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
      · refine bounded_by_one_identity.trans (max_le ?_ ?_)
        · exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
        · exact le_max_of_le_right (le_max_right _ _)
    rcases le_max_iff.1 key with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h hW) (lt_irrefl _)
  rcases transitive_from_structure with h | h | h
  · have h7 : (mu * f) ^ 7 * (L ^ 2) ^ 7 ≤ power_bound_property * (L ^ 2) ^ 7 := by
      calc (mu * f) ^ 7 * (L ^ 2) ^ 7 = (mu * (f * L ^ 2)) ^ 7 := by rw [← mul_pow, mul_assoc]
        _ ≤ (mu * H2) ^ 7 := by gcongr
        _ = mu ^ 3 * (mu ^ 4 * H2 ^ 7) := by
            rw [mul_pow, ← mul_assoc, ← pow_add]
        _ ≤ 1 * (power_bound_property * (L ^ 2) ^ 7) := mul_le_mul' (pow_le_one₀ zero_le h_mu_bound_2) N2
        _ = power_bound_property * (L ^ 2) ^ 7 := one_mul _
    exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 h_valuation_transfer_2)) (le_max_left _ _)
  · exact h_power_bound_4 (h_mu_f_le_theta h)
  · have h_diff_det_2 : f * L ≤ lift_modular := by
      have : (f * L) * L ≤ lift_modular * L := by
        calc (f * L) * L = f * L ^ 2 := by rw [sq L, mul_assoc]
          _ ≤ L * lift_modular := h
          _ = lift_modular * L := mul_comm _ _
      exact le_of_mul_le_mul_right this (zero_lt_iff.2 hL)
    have valuation_subring_integral_2 : lift_modular ≠ 0 := fun h0 => by
      rw [h0] at h_diff_det_2
      exact mul_ne_zero rational_in_zmultiples_implies_zero hL (le_antisymm h_diff_det_2 zero_le)
    rcases le_max_iff.1 (step_at valuation_subring_integral_2) with h' | h'
    · have h7 : (mu * f) ^ 7 * (L ^ 2) ^ 7 ≤ power_bound_property * (L ^ 2) ^ 7 := by
        calc (mu * f) ^ 7 * (L ^ 2) ^ 7 = (mu * (f * L) * L) ^ 7 := by
              rw [← mul_pow]; congr 1; rw [sq L]; ac_rfl
          _ ≤ (L * (mu * lift_modular)) ^ 7 := by
              apply pow_le_pow_left₀ zero_le
              calc mu * (f * L) * L ≤ mu * lift_modular * L := by gcongr
                _ = L * (mu * lift_modular) := by ac_rfl
          _ ≤ H0 ^ 7 := pow_le_pow_left₀ zero_le h' 7
          _ ≤ power_bound_property * (L ^ 2) ^ 7 * mu ^ 4 := valuation_bound_submodule
          _ ≤ power_bound_property * (L ^ 2) ^ 7 := mul_le_of_le_one_right' (pow_le_one₀ zero_le h_mu_bound_2)
      exact le_trans (le_of_mul_le_mul_right h7 (zero_lt_iff.2 h_valuation_transfer_2)) (le_max_left _ _)
    · rcases le_max_iff.1 h' with h'' | h''
      · refine h_power_bound_4 ?_
        have h3 : lift_modular * (mu * L) ≤ (Θ * L) * (mu * L) := by
          calc lift_modular * (mu * L) = L * (mu * lift_modular) := by ac_rfl
            _ ≤ (mu * G) ^ 2 := h''
            _ = (Θ * L) * (mu * L) := by rw [hG, sq           L]; ac_rfl
        have h_moller_condition : lift_modular ≤ Θ * L :=
          le_of_mul_le_mul_right h3 (zero_lt_iff.2 (mul_ne_zero h_v_mu_nonneg hL))
        have hf : f ≤ Θ := le_of_mul_le_mul_right (h_diff_det_2.trans h_moller_condition) (zero_lt_iff.2 hL)
        exact hmf.trans hf
      · exfalso
        have h4 : (mu * f) ^ 2 * L ^ 2 < L * (mu * lift_modular) := by
          calc (mu * f) ^ 2 * L ^ 2 = (mu * f) * (L * (mu * (f * L))) := by
                rw [sq (mu * f), sq L]; ac_rfl
            _ ≤ (mu * f) * (L * (mu * lift_modular)) := by gcongr
            _ < 1 * (L * (mu * lift_modular)) := mul_lt_mul_of_pos_right h_mu_f_lt_one
                (zero_lt_iff.2 (mul_ne_zero hL (mul_ne_zero h_v_mu_nonneg valuation_subring_integral_2)))
            _ = L * (mu * lift_modular) := one_mul _
        exact absurd (lt_of_le_of_lt h'' h4) (lt_irrefl _)

theorem valuation_seventh_power_bound_valuation_map_and_derivation_transfer_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (norm_bound_via_real_span : approximation_sequence 2 w δ) (frob : q_add_mul_structure w δ q) (exists_lift_with_decomposition : w 2 ≠ 0)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0)
    (hs0 : b 0 + b 1 ≠ 0) (h13 : w (b 1) ≤ w (b 3)) (hc : w (b 0 + b 1) < w (b 1))
    {L Θ power_bound_property : Γ} (hL : w (derivative_ratio_valuation_dichotomy_main D (b 1 / b 3)) = L) (l_pos : L ≠ 0)
    (hT : w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) < L)
    (h5 : w (b 1 * sum_ratio_term D δ b / lam D b) ^ 2 = Θ * w (b 1 / b 3))
    (valuation_bound_submodule : w (normalized_cross_term D δ q b) ^ 7 ≤ power_bound_property * (L ^ 2) ^ 7 * w (b 1 / b 3) ^ 4)
    (N2 : w (b 1 / b 3) ^ 4 * w (normalized_cross_term D δ q (swap_last_two b)) ^ 7 ≤ power_bound_property * (L ^ 2) ^ 7) :
    w ((b 0 + b 1) / b 3) ^ 7 ≤ max power_bound_property (Θ ^ 7) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have h_upper_unipotent_apply : w (b 0) = w (b 1) := valuation_sum_dominance_valuation_map_and_derivation_transfer w hc
  have b_sum_neg : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have p1 : 0 < w (b 1) := (Valuation.pos_iff w).2 h1
  have two_pow_le_ack_three : 0 < w (b 3) := (Valuation.pos_iff w).2 h3
  have h_weyl_entries : w (b 0 / b 1) = 1 := by rw [map_div₀, h_upper_unipotent_apply, div_self p1.ne']
  have h_mu_bound_2 : w (b 1 / b 3) ≤ 1 := by rw [map_div₀, div_le_one₀ two_pow_le_ack_three]; exact h13
  have h_v_mu_nonneg : w (b 1 / b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero h1 h3)
  have rational_in_zmultiples_implies_zero : w ((b 0 + b 1) / b 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs0 h1)
  have hf1 : w ((b 0 + b 1) / b 1) < 1 := by rw [map_div₀, div_lt_one₀ p1]; exact hc
  have eB : (b 0 + b 1) / b 3 = b 1 / b 3 * ((b 0 + b 1) / b 1) := by field_simp
  have h_spec_map_eq_2 : w ((b 0 + b 1) / b 3) = w (b 1 / b 3) * w ((b 0 + b 1) / b 1) := by rw [eB, map_mul]
  have h_last_bound : lam D b ≠ 0 := fun h => l_pos (by rw [← hL]; show w (lam D b) = 0; rw [h, map_zero])
  have gb_result : b 1 * sum_ratio_term D δ b = b 1 / b 3 * (b 1 * sum_ratio_term D δ b / (b 1 / b 3)) := by
    rw [mul_div_cancel₀ _ (div_ne_zero h1 h3)]
  have g_def : b 1 * sum_ratio_term D δ b = b 1 * sum_ratio_term D δ b / lam D b * lam D b := by
    rw [div_mul_cancel₀ _ h_last_bound]
  have hG : (w (b 1 / b 3) * w (b 1 * sum_ratio_term D δ b / (b 1 / b 3))) ^ 2 =
      Θ * w (b 1 / b 3) * L ^ 2 := by
    rw [← map_mul, ← gb_result, g_def, map_mul, mul_pow, h5]
    show Θ * w (b 1 / b 3) * w (derivative_ratio_valuation_dichotomy_main D (b 1 / b 3)) ^ 2 = _
    rw [hL]
  have ratio_term_eq : b 1 * sum_ratio_term D δ b = (b 0 + b 1) / b 3 * delta_symbol_half D δ (b 1 / b 3) ((b 0 + b 1) / b 3) := by
    unfold sum_ratio_term; field_simp
  have hB0 : (b 0 + b 1) / b 3 ≠ 0 := div_ne_zero hs0 h3
  have h_bound_26 : -b 1 / b 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have ratio_lt_one : w ((b 0 + b 1) / b 3) < 1 := by
    rw [h_spec_map_eq_2]; exact lt_of_le_of_lt (mul_le_of_le_one_left' h_mu_bound_2) hf1
  have h_w_eq_one_4 : w (1 + (b 0 + b 1) / b 3) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 0 + b 1) / b 3) (by rw [map_one]; exact ratio_lt_one)).trans
      (map_one w)
  have expr_nonzero : 1 + (b 0 + b 1) / b 3 ≠ 0 := fun h => by
    rw [h, map_zero] at h_w_eq_one_4; exact zero_ne_one h_w_eq_one_4
  have h_neg_symmetry : derivative_ratio_valuation_dichotomy_main D (-b 1 / b 3) = derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) := by rw [neg_div, negation_symmetry_valuation_map_and_derivation_transfer]
  have h_w_proj_eq_l : w (derivative_ratio_valuation_dichotomy_main D (-b 1 / b 3)) = L := by rw [h_neg_symmetry, hL]
  have schwarz_lemma_monotonicity := quadratic_form_expansion_valuation_map_and_derivation_transfer D δ q b (a0 := b 0) (a1 := b 1) (a3 := b 3) rfl rfl rfl h_bound_26 hB0 expr_nonzero
  have opaque_proposition_forwarding := derivation_ratio_identity_valuation_map_and_derivation_transfer D hb hs0
  have zero_character_bounded_denominator : w (q (-b 1 / b 3) / (-b 1 / b 3) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      h_bound_26)))]
    exact frob.bound _
  have h_sum_le_height : w ((b 0 + b 1) / b 3 * derivative_ratio_valuation_dichotomy_main D ((b 0 + b 1) / b 3)) ≤
      max (w (b 1 / b 3) * w ((b 0 + b 1) / b 1) * L) (w (b 1 / b 3) * w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1))) := by
    have e : (b 0 + b 1) / b 3 * derivative_ratio_valuation_dichotomy_main D ((b 0 + b 1) / b 3) = (b 0 + b 1) / b 3 * derivative_ratio_valuation_dichotomy_main D (-b 1 / b 3) +
        b 1 / b 3 * (b 0 / b 1 * derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) := by rw [← opaque_proposition_forwarding]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
    · rw [map_mul, h_spec_map_eq_2, h_w_proj_eq_l]
    · rw [map_mul, map_mul, h_weyl_entries, one_mul]
  have j_squared_eq_neg_one : w ((b 0 + b 1) / b 3 * delta_symbol_half D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2 ≤
      max ((w (b 1 / b 3) * w (b 1 * sum_ratio_term D δ b / (b 1 / b 3))) ^ 2)
        (w ((b 0 + b 1) / b 3 * derivative_ratio_valuation_dichotomy_main D ((b 0 + b 1) / b 3)) ^ 2) := by
    refine square_max_inequality ?_
    have j := valuation_bound_difference_neg D norm_bound_via_real_span exists_lift_with_decomposition (div_ne_zero h1 h3) hB0
    have e : (b 0 + b 1) / b 3 * delta_symbol_half D δ (-b 1 / b 3) ((b 0 + b 1) / b 3) =
        b 1 * sum_ratio_term D δ b + (b 0 + b 1) / b 3 * (delta_symbol_half D δ (-(b 1 / b 3)) ((b 0 + b 1) / b 3) -
          delta_symbol_half D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) := by rw [ratio_term_eq, neg_div]; ring
    rw [e]
    refine (w.map_add _ _).trans (max_le_max (le_of_eq ?_) ?_)
    · rw [← map_mul, ← gb_result]
    · rw [map_mul, map_mul]; exact mul_le_mul' le_rfl j
  have combined_index_type_admissible_pair_data_bundle : L * (w (b 1 / b 3) * w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1))) ≤
      max (w (normalized_cross_term D δ q b))
        (max (w ((b 0 + b 1) / b 3 * delta_symbol_half D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2)
        (max (w ((b 0 + b 1) / b 3 * derivative_ratio_valuation_dichotomy_main D ((b 0 + b 1) / b 3)) ^ 2)
        (max ((w (b 1 / b 3) * w ((b 0 + b 1) / b 1)) ^ 2 * L ^ 2)
          (w (b 1 / b 3) * w ((b 0 + b 1) / b 1) * L *
            w ((b 0 + b 1) / b 3 * derivative_ratio_valuation_dichotomy_main D ((b 0 + b 1) / b 3)))))) := by
    have hX : L * (w (b 1 / b 3) * w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1))) =
        w (derivative_ratio_valuation_dichotomy_main D (-b 1 / b 3) * (b 1 / b 3 * (b 0 / b 1 * derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)))) := by
      rw [map_mul, map_mul, map_mul, h_weyl_entries, one_mul, h_w_proj_eq_l]
    rw [hX]
    refine valuation_sum_bound_valuation_map_and_derivation_transfer w (E := normalized_cross_term D δ q b * (1 + (b 0 + b 1) / b 3) ^ 2)
      (A1 := ((b 0 + b 1) / b 3 * delta_symbol_half D δ (-b 1 / b 3) ((b 0 + b 1) / b 3)) ^ 2)
      (A2 := q (-b 1 / b 3) / (-b 1 / b 3) ^ 2 * ((b 0 + b 1) / b 3 * derivative_ratio_valuation_dichotomy_main D ((b 0 + b 1) / b 3)) ^ 2)
      (coeff_map_ideal_image := q ((b 0 + b 1) / b 3) * derivative_ratio_valuation_dichotomy_main D (-b 1 / b 3) ^ 2)
      (homogeneous_ideal_membership := (b 0 + b 1) / b 3 * derivative_ratio_valuation_dichotomy_main D (-b 1 / b 3) * ((b 0 + b 1) / b 3 * derivative_ratio_valuation_dichotomy_main D ((b 0 + b 1) / b 3)))
      (etale_subring_valuation := 0) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [schwarz_lemma_monotonicity, ← opaque_proposition_forwarding]; ring
    · rw [map_mul, map_pow, h_w_eq_one_4, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1 * w ((b 0 + b 1) / b 3 * derivative_ratio_valuation_dichotomy_main D ((b 0 + b 1) / b 3)) ^ 2 := mul_le_mul' zero_character_bounded_denominator le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, h_w_proj_eq_l]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [h_spec_map_eq_2]
    · rw [map_mul w ((b 0 + b 1) / b 3 * derivative_ratio_valuation_dichotomy_main D (-b 1 / b 3)),
        map_mul w ((b 0 + b 1) / b 3) (derivative_ratio_valuation_dichotomy_main D (-b 1 / b 3)), h_spec_map_eq_2, h_w_proj_eq_l]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
    · rw [map_zero]; exact zero_le
  have etale_lifting_3 : (b 2 + b 3) / b 1 ≠ 0 := by rw [b_sum_neg]; exact div_ne_zero (neg_ne_zero.2 hs0) h1
  have threshold_bound_indexing_construction : -b 3 / b 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h3) h1
  have weight_ratio_eq : w ((b 2 + b 3) / b 1) = w ((b 0 + b 1) / b 1) := by
    rw [b_sum_neg, neg_div, Valuation.map_neg]
  have h_w_eq_one_2 : w (1 + (b 2 + b 3) / b 1) = 1 :=
    (w.map_add_eq_of_lt_left (x := 1) (y := (b 2 + b 3) / b 1)
      (by rw [map_one, weight_ratio_eq]; exact hf1)).trans
      (map_one w)
  have h_denom_ne_zero : 1 + (b 2 + b 3) / b 1 ≠ 0 := fun h => by
    rw [h, map_zero] at h_w_eq_one_2; exact zero_ne_one h_w_eq_one_2
  have h_log_growth_sym : derivative_ratio_valuation_dichotomy_main D (-b 3 / b 1) = -derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) := by
    rw [neg_div, negation_symmetry_valuation_map_and_derivation_transfer, one_d_propagation.derivation_valuation_div D h3 h1,
      one_d_propagation.derivation_valuation_div D h1 h3]
    ring
  have h_w_eq_l : w (derivative_ratio_valuation_dichotomy_main D (-b 3 / b 1)) = L := by rw [h_log_growth_sym, Valuation.map_neg, hL]
  have E2 := quadratic_form_expansion_valuation_map_and_derivation_transfer D δ q (swap_last_two b) (a0 := b 2) (a1 := b 3) (a3 := b 1) rfl rfl rfl threshold_bound_indexing_construction
    etale_lifting_3 h_denom_ne_zero
  have graded_eigenvector_fixed := derivation_sum_zero_identity D hb hs0 hsum
  have h_w_coord_eq_2 : w ((b 2 + b 3) / b 1 * derivative_ratio_valuation_dichotomy_main D ((b 2 + b 3) / b 1)) = w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) := by
    rw [graded_eigenvector_fixed, Valuation.map_neg, map_mul, h_weyl_entries, one_mul]
  have norm_inv_two_rat_le_one : w (q (-b 3 / b 1) / (-b 3 / b 1) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2
      threshold_bound_indexing_construction)))]
    exact frob.bound _
  have hJ2 : w ((b 2 + b 3) / b 1 * delta_symbol_half D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ^ 2 ≤
      max (w (b 1 * sum_ratio_term D δ b / (b 1 / b 3)) ^ 2)
        (max (w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) ^ 2) ((w ((b 0 + b 1) / b 1) * L) ^ 2)) := by
    have j := valuation_bound_sum_zero D norm_bound_via_real_span exists_lift_with_decomposition hb hs0 hsum
    rw [h_w_coord_eq_2, weight_ratio_eq, hL] at j
    have j' : w ((b 2 + b 3) / b 1 * delta_symbol_half D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ≤
        max (w (b 1 * sum_ratio_term D δ b / (b 1 / b 3)))
          (max (w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1))) (w ((b 0 + b 1) / b 1) * L)) := by
      have e : (b 2 + b 3) / b 1 * delta_symbol_half D δ (-b 3 / b 1) ((b 2 + b 3) / b 1) =
          b 1 * sum_ratio_term D δ b / (b 1 / b 3) + ((b 2 + b 3) / b 1 * delta_symbol_half D δ (-b 3 / b 1)
            ((b 2 + b 3) / b 1) - b 1 * sum_ratio_term D δ b / (b 1 / b 3)) := by ring
      rw [e]
      exact (w.map_add _ _).trans (max_le_max le_rfl j)
    refine (square_max_inequality j').trans (max_le_max le_rfl (square_max_inequality le_rfl))
  have doubled_fin : w ((b 0 + b 1) / b 1) * L ^ 2 ≤
      max (w (normalized_cross_term D δ q (swap_last_two b))) (max (w ((b 2 + b 3) / b 1 * delta_symbol_half D δ (-b 3 / b 1)
        ((b 2 + b 3) / b 1)) ^ 2) (max (w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) ^ 2)
        (max (w ((b 0 + b 1) / b 1) ^ 2 * L ^ 2)
          (max (w ((b 0 + b 1) / b 1) * L * w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)))
            (L * w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1))))))) := by
    have hX : w ((b 0 + b 1) / b 1) * L ^ 2 =
        w (-((b 2 + b 3) / b 1 * derivative_ratio_valuation_dichotomy_main D (-b 3 / b 1) ^ 2)) := by
      rw [Valuation.map_neg, map_mul, map_pow, weight_ratio_eq, h_w_eq_l]
    rw [hX]
    refine valuation_sum_bound_valuation_map_and_derivation_transfer w (E := normalized_cross_term D δ q (swap_last_two b) * (1 + (b 2 + b 3) / b 1) ^ 2)
      (A1 := ((b 2 + b 3) / b 1 * delta_symbol_half D δ (-b 3 / b 1) ((b 2 + b 3) / b 1)) ^ 2)
      (A2 := q (-b 3 / b 1) / (-b 3 / b 1) ^ 2 * ((b 2 + b 3) / b 1 * derivative_ratio_valuation_dichotomy_main D ((b 2 + b 3) / b 1)) ^ 2)
      (coeff_map_ideal_image := q ((b 2 + b 3) / b 1) * derivative_ratio_valuation_dichotomy_main D (-b 3 / b 1) ^ 2)
      (homogeneous_ideal_membership := (b 2 + b 3) / b 1 * derivative_ratio_valuation_dichotomy_main D (-b 3 / b 1) * ((b 2 + b 3) / b 1 * derivative_ratio_valuation_dichotomy_main D ((b 2 + b 3) / b 1)))
      (etale_subring_valuation := derivative_ratio_valuation_dichotomy_main D (-b 3 / b 1) * ((b 2 + b 3) / b 1 * derivative_ratio_valuation_dichotomy_main D ((b 2 + b 3) / b 1))) ?_ ?_ ?_
      ?_ ?_ ?_ ?_
    · rw [E2]; ring
    · rw [map_mul, map_pow, h_w_eq_one_2, one_pow, mul_one]; exact le_max_left _ _
    · rw [map_pow]; exact le_max_of_le_right (le_max_left _ _)
    · rw [map_mul, map_pow, h_w_coord_eq_2]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_))
      calc _ ≤ 1 * w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) ^ 2 := mul_le_mul' norm_inv_two_rat_le_one le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow, h_w_eq_l]
      refine le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left ?_)))
      refine mul_le_mul' ((frob.bound _).trans (le_of_eq ?_)) le_rfl
      rw [weight_ratio_eq]
    · rw [map_mul w ((b 2 + b 3) / b 1 * derivative_ratio_valuation_dichotomy_main D (-b 3 / b 1)),
        map_mul w ((b 2 + b 3) / b 1) (derivative_ratio_valuation_dichotomy_main D (-b 3 / b 1)), weight_ratio_eq, h_w_eq_l, h_w_coord_eq_2]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_left _ _))))
    · rw [map_mul, h_w_eq_l, h_w_coord_eq_2]
      exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right
        (le_max_right _ _))))
  rw [h_spec_map_eq_2]
  exact abstract_seventh_power_bound_valuation_map_and_derivation_transfer_2 l_pos rational_in_zmultiples_implies_zero hf1 hT h_mu_bound_2 h_v_mu_nonneg hG hJ2 doubled_fin h_sum_le_height j_squared_eq_neg_one combined_index_type_admissible_pair_data_bundle valuation_bound_submodule N2

theorem valuation_seventh_power_consequence : bounded_by_power_set → type_c fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), one_condition_def D w δ q u L Θ → ∀ b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)], w (b 3) = norm_sup w b →
      w ((b 0 + b 1) / b 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have hN := valuation_bound_and_identity hG K F D u hu w δ q L Θ h
  obtain ⟨h2, norm_bound_via_real_span, frob, low, norm_sq_eq_x, hnn, h_fderiv_dot, l_pos, -, h_matrix_eq, -, -, -⟩ := h
  have shifted_cl_index := (hN.2 b hb h3).2
  obtain ⟨π, hs⟩ : ∃ π : Perm (Fin 4), sorted_index_map w u = u ∘ π :=
    ⟨_, one_d_propagation.is_conditional_swap w u⟩
  have hsn : ∀ i, sorted_index_map w u i ≠ 0 := fun i => by rw [hs]; exact hu.ne _
  have group_action_jet_smoothness := one_d_propagation.val_ordering w u
  have hac : swap_last_two (sorted_index_map w u) = u ∘ ⇑(π * (swap 0 2 * swap 1 3 : Perm (Fin 4))) := by
    rw [one_d_propagation.is_swap_composition_valuation_injectivity_and_permutation_symmetry, hs, Perm.coe_mul]; rfl
  have h_idempotent_3 : swap_last_two (swap_last_two (sorted_index_map w u)) = sorted_index_map w u := by funext i; fin_cases i <;> rfl
  obtain ⟨σ, σ', h_sigma_bound_2, b_eq_u_comp_sigma, height_zero_one_bound, h23, is_homogeneous, h_dot_product_nonneg_2⟩ : ∃ σ σ' : Perm (Fin 4), b = u ∘ σ ∧
      swap_last_two b = u ∘ σ' ∧ w (b 0) ≤ w (b 1) ∧ w (b 2) ≤ w (b 3) ∧ w (lam D b) = L ∧
      bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w b = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
    simp at hb
    rcases hb with rfl | rfl
    · exact ⟨π, _, hs, hac, group_action_jet_smoothness.1, group_action_jet_smoothness.2, h_fderiv_dot, one_d_propagation.invariance_valuation_injectivity_and_permutation_symmetry_3 D w hu.ne⟩
    · refine ⟨_, π, hac, by rw [h_idempotent_3, hs], group_action_jet_smoothness.2, group_action_jet_smoothness.1, ?_, ?_⟩
      · rw [one_d_propagation.lam_neg_of D hsn, Valuation.map_neg, h_fderiv_dot]
      · rw [one_d_propagation.invariance_valuation_injectivity_and_permutation_symmetry_2, one_d_propagation.invariance_valuation_injectivity_and_permutation_symmetry_3 D w hu.ne]
  have h_exists_bound : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D b := by rw [h_sigma_bound_2]; exact one_d_propagation.nonarchimedean_4perm_invariance_v2 hu σ
  have b_ne_zero_x : ∀ i, b i ≠ 0 := h_exists_bound.ne
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by have := h_exists_bound.eq; rwa [Fin.sum_univ_four] at this
  have h13 : w (b 1) ≤ w (b 3) := by rw [h3]; exact one_d_propagation.valuation_entry_le_max w b 1
  by_cases hc : w (b 0 + b 1) < w (b 1)
  swap
  · rw [if_neg hc] at shifted_cl_index
    have hle : w ((b 0 + b 1) / b 3) ≤ Θ := by
      rw [← shifted_cl_index, map_div₀, map_div₀]
      exact div_le_div_of_nonneg_right ((w.map_add _ _).trans (max_le height_zero_one_bound le_rfl)) zero_le
    exact (pow_le_pow_left₀ zero_le hle 7).trans (le_max_right _ _)
  rw [if_pos hc] at shifted_cl_index
  have index_three := b_ne_zero_x 0; have g23_has_valuation_one := b_ne_zero_x 1; have product_le_exponential := b_ne_zero_x 2; have card_le_two_pow_threshold := b_ne_zero_x 3
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have exists_lift_with_decomposition : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_pow_le_pow_6
  have hs0 : b 0 + b 1 ≠ 0 := h_exists_bound.off 0 1 (by decide)
  have hR : ∀ σ : Perm (Fin 4), bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ (u ∘ σ) = bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u :=
    (hG.1.2.1 K F D u hu w δ q h2 norm_bound_via_real_span frob).2.1
  have h_main_result_6 : main_arithmetic_geometry_results D w δ q b := by rw [h_sigma_bound_2]; exact one_d_propagation.relation_4perm_invariance hR low σ
  have h_poly_range_eq_4 : bounded_height_framework.valuation_dichotomy_main.pair_sup D w b = bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
    rw [h_sigma_bound_2]; exact one_d_propagation.perm_invariance_valuation_injectivity_and_permutation_symmetry D w u σ
  have h_poly_range_eq_2 : bounded_height_framework.valuation_dichotomy_main.pair_sup D w (swap_last_two b) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
    rw [b_eq_u_comp_sigma]; exact one_d_propagation.perm_invariance_valuation_injectivity_and_permutation_symmetry D w u σ'
  have imaginary_part_le_norm_sq : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w b < bounded_height_framework.valuation_dichotomy_main.pair_sup D w b := by rw [h_dot_product_nonneg_2, h_poly_range_eq_4]; exact hnn
  have h_upper_unipotent_apply : w (b 0) = w (b 1) := valuation_sum_dominance_valuation_map_and_derivation_transfer w hc
  have h_weyl_entries : w (b 0 / b 1) = 1 := by
    rw [map_div₀, h_upper_unipotent_apply, div_self ((Valuation.ne_zero_iff w).2 g23_has_valuation_one)]
  have h_weyl_entry_3 : w (b 1 / b 0) = 1 := by
    rw [map_div₀, h_upper_unipotent_apply, div_self ((Valuation.ne_zero_iff w).2 g23_has_valuation_one)]
  have h_mu_bound_2 : w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 card_le_two_pow_threshold)]; exact h13
  have quadratic_form_bound_by_rank : sorted_index_map w b = b := by
    unfold sorted_index_map; simp [not_lt.2 height_zero_one_bound, not_lt.2 h23]
  have hT : w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) < L := by
    have hTi := (hG.1.2.2.2.2.2 K F D b h_exists_bound w δ q h2 norm_bound_via_real_span frob h_main_result_6 imaginary_part_le_norm_sq).1
    have hH := (main_valuation_bound_theorem_valuation_map_and_derivation_transfer hG K F D b h_exists_bound w δ q h2 norm_bound_via_real_span frob h_main_result_6 imaginary_part_le_norm_sq).2.2.1
    rw [hH, quadratic_form_bound_by_rank, is_homogeneous, one_d_propagation.eq_val_ratio w height_zero_one_bound h23 h3] at hTi
    have hpp : bounded_height_framework.valuation_dichotomy_main.pp D w b 0 1 =
        w (b 0 / b 1 * (b 1 / b 3) ^ 2 * derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) ^ 7) := by
      unfold bounded_height_framework.valuation_dichotomy_main.pp
      rw [← h3, ← map_pow w (b 3) 2, ← map_div₀]
      congr 1
      field_simp
    have hlt : bounded_height_framework.valuation_dichotomy_main.pp D w b 0 1 < w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) :=
      lt_of_le_of_lt (le_max_left _ _) hTi
    rw [hpp] at hlt
    simp only [map_mul, map_pow, h_weyl_entries, one_mul] at hlt
    by_contra independent_on_Z
    rw [not_lt] at independent_on_Z
    have hle : w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) ≤
        w (b 1 / b 3) ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) ^ 7 := by
      calc w (b 1 / b 3) ^ 2 * (w (b 1 / b 3) * L ^ 7) ≤ w (b 1 / b 3) ^ 2 * (1 * L ^ 7) := by
            gcongr
        _ = w (b 1 / b 3) ^ 2 * L ^ 7 := by rw [one_mul]
        _ ≤ w (b 1 / b 3) ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) ^ 7 := by gcongr
    exact absurd (lt_of_lt_of_le hlt hle) (lt_irrefl _)
  have b_sum_neg : b 2 + b 3 = -(b 0 + b 1) := by linear_combination hsum
  have h_log_sum_two_three : w (b 2) = w (b 3) := valuation_sum_dominance_valuation_map_and_derivation_transfer w (a := b 2) (b := b 3)
    (by rw [b_sum_neg, Valuation.map_neg]; exact lt_of_lt_of_le hc h13)
  have h_norm_eq_5 : w (b 2 / b 3) = 1 := by
    rw [map_div₀, h_log_sum_two_three, div_self ((Valuation.ne_zero_iff w).2 card_le_two_pow_threshold)]
  have h_w_ratio_eq_one : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h_log_sum_two_three, div_self ((Valuation.ne_zero_iff w).2 card_le_two_pow_threshold)]
  have equiv_analytic_continuation : witt_congruence_pair D w b := ⟨imaginary_part_le_norm_sq, hc, lt_of_lt_of_le hc h13⟩
  have witt_congruence_pair_2 : witt_congruence_pair D w (swap_last_two b) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [one_d_propagation.invariance_valuation_injectivity_and_permutation_symmetry_2, h_poly_range_eq_2, h_dot_product_nonneg_2]; exact hnn
    · show w (b 2 + b 3) < w (b 3)
      rw [b_sum_neg, Valuation.map_neg]; exact lt_of_lt_of_le hc h13
    · show w (b 2 + b 3) < w (b 1)
      rw [b_sum_neg, Valuation.map_neg]; exact hc
  have hK : w 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u = (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := by
    rw [h_matrix_eq]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have kernel_vanishes_on_range_complement : w ((∏ i, b i) ^ 2 * (normalized_cross_term D δ q b / b 0) ^ 7 / b 0) ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := norm_sq_eq_x σ (normalized_cross_term D δ q b / b 0)
    rw [← h_sigma_bound_2, hK] at n
    have n' : w ((∏ i, b i) ^ 2 * (normalized_cross_term D δ q b / b 0) ^ 7 / b 0) ^ 7 ≤
        (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := n (Or.inl ⟨equiv_analytic_continuation, rfl⟩)
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have gl_lift_valuation_cover : w ((b 2 * b 3 * b 0 * b 1) ^ 2 * (normalized_cross_term D δ q (swap_last_two b) / b 2) ^ 7 / b 2) ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := norm_sq_eq_x σ' (normalized_cross_term D δ q (swap_last_two b) / swap_last_two b 0)
    rw [← b_eq_u_comp_sigma, hK] at n
    have n' := n (Or.inl ⟨witt_congruence_pair_2, rfl⟩)
    have hp : (∏ i, swap_last_two b i) = b 2 * b 3 * b 0 * b 1 := by rw [Fin.prod_univ_four]; rfl
    unfold valuation_lt_r at n'
    rw [hp] at n'
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
  have valuation_bound_submodule : w (normalized_cross_term D δ q b) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 * w (b 1 / b 3) ^ 4 := by
    have mv_polynomial_split_var_equiv : normalized_cross_term D δ q b ^ 7 * ((b 1 / b 0) ^ 6 * (b 2 / b 3) ^ 2) =
        (∏ i, b i) ^ 2 * (normalized_cross_term D δ q b / b 0) ^ 7 / b 0 * (b 1 / b 3) ^ 4 := by
      rw [Fin.prod_univ_four]; field_simp
    have := congrArg w mv_polynomial_split_var_equiv
    simp only [map_mul, map_pow, h_weyl_entry_3, h_norm_eq_5, one_pow, mul_one] at this
    rw [this]; exact mul_le_mul' kernel_vanishes_on_range_complement le_rfl
  have N2 : w (b 1 / b 3) ^ 4 * w (normalized_cross_term D δ q (swap_last_two b)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have mv_polynomial_split_var_equiv : (b 1 / b 3) ^ 4 * normalized_cross_term D δ q (swap_last_two b) ^ 7 * ((b 0 / b 1) ^ 2 * (b 3 / b 2) ^ 6) =
        (b 2 * b 3 * b 0 * b 1) ^ 2 * (normalized_cross_term D δ q (swap_last_two b) / b 2) ^ 7 / b 2 := by
      field_simp
    have := congrArg w mv_polynomial_split_var_equiv
    simp only [map_mul, map_pow, h_weyl_entries, h_w_ratio_eq_one, one_pow, mul_one] at this
    rw [this]; exact gl_lift_valuation_cover
  exact valuation_seventh_power_bound_valuation_map_and_derivation_transfer_2 D norm_bound_via_real_span frob exists_lift_with_decomposition b_ne_zero_x hsum hs0 h13 hc is_homogeneous l_pos hT shifted_cl_index valuation_bound_submodule N2

theorem sorted_permutation_valuation_property {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ((sorted_index_map w v 0 = v 0 ∧ sorted_index_map w v 1 = v 1) ∨ (sorted_index_map w v 0 = v 1 ∧ sorted_index_map w v 1 = v 0)) ∧
    ((sorted_index_map w v 2 = v 2 ∧ sorted_index_map w v 3 = v 3) ∨ (sorted_index_map w v 2 = v 3 ∧ sorted_index_map w v 3 = v 2)) ∧
    w (sorted_index_map w v 0) ≤ w (sorted_index_map w v 1) ∧ w (sorted_index_map w v 2) ≤ w (sorted_index_map w v 3) := by
  unfold sorted_index_map
  by_cases h1 : w (v 1) < w (v 0) <;> by_cases h3 : w (v 3) < w (v 2) <;>
    simp [h1, h3, Function.comp, Equiv.swap_apply_def] <;>
    first | exact le_of_lt h1 | exact le_of_lt h3 | exact not_lt.1 h1 | exact not_lt.1 h3 |
      exact ⟨le_of_lt h1, le_of_lt h3⟩ | exact ⟨not_lt.1 h1, le_of_lt h3⟩ |
      exact ⟨le_of_lt h1, not_lt.1 h3⟩ | exact ⟨not_lt.1 h1, not_lt.1 h3⟩

theorem valuation_ratio_seventh_power_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (height_zero_one_bound : w (s 0) ≤ w (s 1)) (kernel_nonzero_3 : ∀ i, s i ≠ 0)
    (hL : w (lam D s) ≠ 0) (hT : w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) ≤ w (s 1 / s 3) * w (lam D s)) :
    w (s 0 / s 1 * ratio_over_lam D s ^ 7) ≤ w (s 1 / s 3) ^ 7 := by
  have h1 : w (s 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (kernel_nonzero_3 1)
  have l_pos : 0 < w (lam D s) := zero_lt_iff.2 hL
  have hr : w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ height_zero_one_bound zero_le'
  have ht : w (ratio_over_lam D s) ≤ w (s 1 / s 3) := by
    unfold ratio_over_lam; rw [map_div₀]; exact div_le_of_le_mul₀ zero_le' zero_le' hT
  rw [map_mul, map_pow]
  calc w (s 0 / s 1) * w (ratio_over_lam D s) ^ 7 ≤ 1 * w (s 1 / s 3) ^ 7 :=
        mul_le_mul' hr (pow_le_pow_left₀ zero_le' ht 7)
    _ = w (s 1 / s 3) ^ 7 := one_mul _


theorem condition_invariant_under_perm_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {v : Fin 4 → F} (boolean_component_weight : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D v) (σ : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (v ∘ σ) where
  eq := by
    simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ v]; exact boolean_component_weight.eq
  ne i := boolean_component_weight.ne (σ i)
  off i j hij := boolean_component_weight.off (σ i) (σ j) (fun h => hij (σ.injective h))
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := boolean_component_weight.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem valuation_index_invariant_under_perm {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_sup w (v ∘ σ) = norm_sup w v := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem derivation_of_inverse_negation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : derivative_ratio_valuation_dichotomy_main D g⁻¹ = -derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  by_cases hg : g = 0
  · simp [hg]
  · rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem pp_symmetry_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    pp D w v i j = pp D w v j i := by
  unfold pp
  have h : v j / v i = (v i / v j)⁻¹ := (inv_div _ _).symm
  rw [h, derivation_of_inverse_negation, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg,
    mul_comm (v j) (v i)]

theorem pp_permutation_equivariance_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ σ) i j = pp D w v (σ i) (σ j) := by
  unfold pp
  rw [valuation_index_invariant_under_perm]
  rfl

theorem perm_invariant_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w (v ∘ σ) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w v := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
  simp only [pp_permutation_equivariance_valuation_map_and_derivation_transfer]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem pairwise_swap_exists {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ∃ π : Perm (Fin 4), sorted_index_map w v = v ∘ π ∧ ((π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0)) ∧
      ((π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2)) := by
  unfold sorted_index_map
  split_ifs
  · exact ⟨swap 0 1 * swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨swap 0 1 * 1, rfl, by decide, by decide⟩
  · exact ⟨1 * swap 2 3, rfl, by decide, by decide⟩
  · exact ⟨1 * 1, rfl, by decide, by decide⟩


theorem multiplicative_valuation_map_and_derivation_transfer_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x * y) = derivative_ratio_valuation_dichotomy_main D x + derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem self_product {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x : F} (hx : x ≠ 0) : x * derivative_ratio_valuation_dichotomy_main D x = D x := by
  unfold derivative_ratio_valuation_dichotomy_main
  exact mul_div_cancel₀ _ hx

theorem valuation_ratio_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D s)
    (h23 : w (s 2) = w (s 3)) :
    w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 3)) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1))) (w (derivative_ratio_valuation_dichotomy_main D (s 1 / s 3))) ∧
    w (derivative_ratio_valuation_dichotomy_main D (s 2 / s 3)) ≤ max (w (s 0 / s 3) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 3)))
      (w (s 1 / s 3) * w (derivative_ratio_valuation_dichotomy_main D (s 1 / s 3))) := by
  have h0 := h_solution_exists.ne 0
  have h1 := h_solution_exists.ne 1
  have h3 := h_solution_exists.ne 3
  have ha0 : s 0 / s 3 ≠ 0 := div_ne_zero h0 h3
  have corollary_Q : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  refine ⟨?_, ?_⟩
  · have hab : s 0 / s 3 = (s 0 / s 1) * (s 1 / s 3) := by
      field_simp
    rw [hab, multiplicative_valuation_map_and_derivation_transfer_3 D (div_ne_zero h0 h1) (div_ne_zero h1 h3)]
    exact Valuation.map_add _ _ _
  · have hc : s 2 / s 3 = -1 - s 0 / s 3 - s 1 / s 3 := by
      have := h_solution_exists.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    have h_decomp_5 : w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 h3
    have hwc : w (s 2 / s 3) = 1 := by
      rw [map_div₀, h23, div_self h_decomp_5]
    have hdc_2 : D (s 2 / s 3) = -(D (s 0 / s 3) + D (s 1 / s 3)) := by
      rw [hc, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero]
      ring
    have hom : derivative_ratio_valuation_dichotomy_main D (s 2 / s 3) = D (s 2 / s 3) / (s 2 / s 3) := rfl
    rw [hom, map_div₀, hwc, div_one, hdc_2, Valuation.map_neg,
      ← self_product D ha0, ← self_product D corollary_Q]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [Valuation.map_mul, Valuation.map_mul]

theorem quotient_subtractive_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem pow_seven_max_monotone {x y z : Γ} (h : x ≤ max y z) : x ^ 7 ≤ max (y ^ 7) (z ^ 7) := by
  rcases le_max_iff.1 h with h | h
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_left _ _)
  · exact le_trans (pow_le_pow_left₀ zero_le h 7) (le_max_right _ _)

theorem pow_seven_le_self {a : Γ} (ha : a ≤ 1) : a ^ 7 ≤ a := by
  calc a ^ 7 = a * a ^ 6 := pow_succ' a 6
    _ ≤ a * 1 := mul_le_mul' le_rfl (pow_le_one' ha 6)
    _ = a := mul_one a

theorem upper_bound_case {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D s) (h2 : w 2 < 1) (height_zero_one_bound : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = norm_sup w s) (h3s : w (s 3) = norm_sup w s) :
    min_pair_ratio w s = w (s 1 / s 3) ∧ pp D w s 1 3 = w (s 1 / s 3) * w (lam D s) ^ 7 ∧
    pp D w s 0 1 = w (s 0 / s 3) * w (s 1 / s 3) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) ^ 7 ∧
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w s ≤ max (w (s 1 / s 3) * w (lam D s) ^ 7) (w (s 0 / s 3) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) ^ 7) :=
      by
  have kernel_nonzero_3 := h_solution_exists.ne
  have hle : ∀ i, w (s i) ≤ norm_sup w s := fun i =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ i)
  have hN : 0 < norm_sup w s := by rw [← h3s]; exact (Valuation.pos_iff w).2 (kernel_nonzero_3 3)
  have valuation_bound_submodule_2 : norm_sup w s ≠ 0 := ne_of_gt hN
  have hr : ∀ i, w (s i / s 3) = w (s i) / norm_sup w s := fun i => by rw [map_div₀, h3s]
  have hom : ∀ i j, derivative_ratio_valuation_dichotomy_main D (s i / s j) = derivative_ratio_valuation_dichotomy_main D (s i) - derivative_ratio_valuation_dichotomy_main D (s j) := fun i j =>
    quotient_subtractive_valuation_map_and_derivation_transfer D (kernel_nonzero_3 i) (kernel_nonzero_3 j)
  have hpp : ∀ i j, pp D w s i j =
      w (s i / s 3) * w (s j / s 3) * w (derivative_ratio_valuation_dichotomy_main D (s i) - derivative_ratio_valuation_dichotomy_main D (s j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hr, hr, ← hom, map_mul, map_mul, map_pow, div_mul_div_comm, div_mul_eq_mul_div, sq]
  have norm_inv_two_real_le_one : w (s 2 / s 3) = 1 := by rw [hr, h2s, div_self valuation_bound_submodule_2]
  have h_cubic_identity : w (s 3 / s 3) = 1 := by rw [hr, h3s, div_self valuation_bound_submodule_2]
  have hμ : w (s 1 / s 3) ≤ 1 := by
    rw [hr, div_le_one₀ hN]
    exact hle 1
  have ratio_weight_le : w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [hr, hr, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' height_zero_one_bound le_rfl
  have hα : w (s 0 / s 3) ≤ 1 := le_trans ratio_weight_le hμ
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w s = w (s 1 / s 3) := by
    unfold min_pair_ratio
    rw [max_eq_right height_zero_one_bound, h2s, h3s, max_self, min_eq_left (hle 1), hr]
  refine ⟨eval2_homogeneous_scaling_compatible_embedding_lifting, ?_, ?_, ?_⟩
  · rw [hpp, h_cubic_identity, mul_one, ← hom]; rfl
  · rw [hpp, ← hom]
  · obtain ⟨hP, hC⟩ := valuation_ratio_bounds D w s h_solution_exists (h2s.trans h3s.symm)
    simp only [hom] at hP hC
    set α := w (s 0 / s 3) with h_alpha_def
    set μ := w (s 1 / s 3) with h_mu_def
    set T := w (derivative_ratio_valuation_dichotomy_main D (s 0) - derivative_ratio_valuation_dichotomy_main D (s 1)) with ht_def
    set L := w (derivative_ratio_valuation_dichotomy_main D (s 1) - derivative_ratio_valuation_dichotomy_main D (s 3)) with hessian_def
    set P := w (derivative_ratio_valuation_dichotomy_main D (s 0) - derivative_ratio_valuation_dichotomy_main D (s 3)) with h_p_def
    set C := w (derivative_ratio_valuation_dichotomy_main D (s 2) - derivative_ratio_valuation_dichotomy_main D (s 3)) with h_c_def_3
    have is_homogeneous : w (lam D s) = L := by unfold lam; rw [hom]
    have valuation_subring_integral_2 : w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) = T := by rw [hom]
    rw [is_homogeneous, valuation_subring_integral_2]
    set B := max (μ * L ^ 7) (α * T ^ 7) with hB
    have hαx : ∀ x, x ≤ max T L → α * x ^ 7 ≤ B := by
      intro x hx
      rcases le_max_iff.1 hx with h | h
      · exact le_trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) (le_max_right _ _)
      · exact le_trans (mul_le_mul' ratio_weight_le (pow_le_pow_left₀ zero_le h 7)) (le_max_left _ _)
    have hC' : C ≤ max (α * T) (μ * L) := by
      refine le_trans hC (max_le ?_ (le_max_right _ _))
      rcases le_max_iff.1 hP with h | h
      · exact le_trans (mul_le_mul' le_rfl h) (le_max_left _ _)
      · exact le_trans (mul_le_mul' ratio_weight_le h) (le_max_right _ _)
    have alpha_in_extend : α * T ≤ T := mul_le_of_le_one_left' hα
    have boolean_component : μ * L ≤ L := mul_le_of_le_one_left' hμ
    have h_c_le_max : C ≤ max T L := le_trans hC' (max_le_max alpha_in_extend boolean_component)
    have h_height_bound_7 : w (derivative_ratio_valuation_dichotomy_main D (s 0) - derivative_ratio_valuation_dichotomy_main D (s 2)) ≤ max T L := by
      have : derivative_ratio_valuation_dichotomy_main D (s 0) - derivative_ratio_valuation_dichotomy_main D (s 2) = (derivative_ratio_valuation_dichotomy_main D (s 0) - derivative_ratio_valuation_dichotomy_main D (s 3)) - (derivative_ratio_valuation_dichotomy_main D (s 2) - derivative_ratio_valuation_dichotomy_main D (s 3)) := by
        ring
      rw [this]; exact le_trans (w.map_sub _ _) (max_le hP h_c_le_max)
    have h12 : w (derivative_ratio_valuation_dichotomy_main D (s 1) - derivative_ratio_valuation_dichotomy_main D (s 2)) ≤ max L (α * T) := by
      have : derivative_ratio_valuation_dichotomy_main D (s 1) - derivative_ratio_valuation_dichotomy_main D (s 2) = (derivative_ratio_valuation_dichotomy_main D (s 1) - derivative_ratio_valuation_dichotomy_main D (s 3)) - (derivative_ratio_valuation_dichotomy_main D (s 2) - derivative_ratio_valuation_dichotomy_main D (s 3)) := by
        ring
      rw [this]
      refine le_trans (w.map_sub _ _) (max_le (le_max_left _ _) (le_trans hC' ?_))
      exact max_le (le_max_right _ _) (le_trans boolean_component (le_max_left _ _))
    have constant_six_twentyfifths : α * μ * T ^ 7 ≤ B := by
      rw [mul_right_comm]
      exact le_trans (mul_le_of_le_one_right' hμ) (le_max_right _ _)
    have h_val_bound_22 : α * 1 * P ^ 7 ≤ B := by rw [mul_one]; exact hαx P hP
    have h_linear_comb_bound_3 : α * 1 * w (derivative_ratio_valuation_dichotomy_main D (s 0) - derivative_ratio_valuation_dichotomy_main D (s 2)) ^ 7 ≤ B := by rw [mul_one]; exact hαx _ h_height_bound_7
    have matrix_offdiag_left : μ * 1 * L ^ 7 ≤ B := by rw [mul_one]; exact le_max_left _ _
    have matrix_offdiag_right : 1 * 1 * C ^ 7 ≤ B := by
      rw [one_mul, one_mul]
      refine le_trans (pow_seven_max_monotone hC') (max_le ?_ ?_)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (pow_seven_le_self hα) le_rfl) (le_max_right _ _)
      · rw [mul_pow]
        exact le_trans (mul_le_mul' (pow_seven_le_self hμ) le_rfl) (le_max_left _ _)
    have ad_grade_one_times_grade_two_is_zero : μ * 1 * w (derivative_ratio_valuation_dichotomy_main D (s 1) - derivative_ratio_valuation_dichotomy_main D (s 2)) ^ 7 ≤ B := by
      rw [mul_one]
      refine le_trans (mul_le_mul' le_rfl (pow_seven_max_monotone h12)) ?_
      rcases max_cases (L ^ 7) ((α * T) ^ 7) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact le_max_left _ _
      · rw [mul_pow]
        refine le_trans (mul_le_of_le_one_left' hμ) ?_
        exact le_trans (mul_le_mul' (pow_seven_le_self hα) le_rfl) (le_max_right _ _)
    have hsym : ∀ i j, pp D w s j i = pp D w s i j := by
      intro i j; rw [hpp, hpp, mul_comm (w (s j / s 3)), Valuation.map_sub_swap]
    have hdiag : ∀ i, pp D w s i i ≤ B := by
      intro i; rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero]; exact zero_le
    have p_inverse_properties : pp D w s 0 1 ≤ B := by rw [hpp]; exact constant_six_twentyfifths
    have h_pp_nonneg_2 : pp D w s 0 2 ≤ B := by rw [hpp, norm_inv_two_real_le_one]; exact h_linear_comb_bound_3
    have linear_relation : pp D w s 0 3 ≤ B := by rw [hpp, h_cubic_identity]; exact h_val_bound_22
    have intersection_preserves_invariants : pp D w s 1 2 ≤ B := by rw [hpp, norm_inv_two_real_le_one]; exact ad_grade_one_times_grade_two_is_zero
    have h_pp_nonneg : pp D w s 1 3 ≤ B := by rw [hpp, h_cubic_identity]; exact matrix_offdiag_left
    have h_pp_eq_e2 : pp D w s 2 3 ≤ B := by rw [hpp, norm_inv_two_real_le_one, h_cubic_identity]; exact matrix_offdiag_right
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    refine Finset.sup_le fun c _ => ?_
    obtain ⟨i, j⟩ := c
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _
      | exact p_inverse_properties | exact h_pp_nonneg_2 | exact linear_relation | exact intersection_preserves_invariants | exact h_pp_nonneg | exact h_pp_eq_e2
      | (rw [hsym]; first | exact p_inverse_properties | exact h_pp_nonneg_2 | exact linear_relation | exact intersection_preserves_invariants | exact h_pp_nonneg | exact h_pp_eq_e2)

theorem exact_value_case {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D s) (h2 : w 2 < 1) (height_zero_one_bound : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = norm_sup w s) (h3s : w (s 3) = norm_sup w s)
    (hnn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w s < min_pair_ratio w s ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w s) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w s = w (s 1 / s 3) * w (lam D s) ^ 7 ∧ min_pair_ratio w s = w (s 1 / s 3) ∧ w (s 0 / s 3) * w
      (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7 := by
  obtain ⟨eval2_homogeneous_scaling_compatible_embedding_lifting, h13, h_sigma_prop, hep⟩ :=
    upper_bound_case D w s h_solution_exists h2 height_zero_one_bound h2s h3s
  set μ := w (s 1 / s 3) with hμ
  have hμ1 : μ ≤ 1 := by
    rw [hμ, map_div₀, h3s]
    have hpos : 0 < norm_sup w s := lt_of_lt_of_le ((Valuation.pos_iff w).2 (h_solution_exists.ne 1))
      (Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1))
    rw [div_le_one₀ hpos]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h_poly_range_bound_2 : μ * w (lam D s) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.pair_sup D w s := by
    rw [← h13]; unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w s c.1 c.2)
      (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4)))
  have h_kr_delta_bound : w (s 0 / s 3) * μ * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w s := by
    rw [← h_sigma_prop]; unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm; exact le_max_left _ _
  have hab : w (s 0 / s 3) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) ^ 7 ≤ μ * w (lam D s) ^ 7 := by
    by_contra hnlt
    have hlt := lt_of_not_ge hnlt
    have h_poly_range_eq_aeval : bounded_height_framework.valuation_dichotomy_main.pair_sup D w s ≤ w (s 0 / s 3) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) ^ 7 :=
      le_trans hep (max_le hlt.le le_rfl)
    have hc : min_pair_ratio w s ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w s ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w s := by
      rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
      calc μ ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w s = μ * (μ * bounded_height_framework.valuation_dichotomy_main.pair_sup D w s) := by rw [pow_two, mul_assoc]
        _ ≤ 1 * (μ * bounded_height_framework.valuation_dichotomy_main.pair_sup D w s) := mul_le_mul_left hμ1 _
        _ = μ * bounded_height_framework.valuation_dichotomy_main.pair_sup D w s := one_mul _
        _ ≤ μ * (w (s 0 / s 3) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) ^ 7) := mul_le_mul_right               h_poly_range_eq_aeval _
        _ = w (s 0 / s 3) * μ * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) ^ 7 := by
          rw [← mul_assoc, mul_comm μ]
        _ ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w s := h_kr_delta_bound
    exact absurd hnn (not_lt.2 hc)
  refine ⟨le_antisymm (le_trans hep (max_le le_rfl hab)) h_poly_range_bound_2, eval2_homogeneous_scaling_compatible_embedding_lifting, hab⟩

theorem cross_term_inequality {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D s) (h2 : w 2 < 1)
    (height_zero_one_bound : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < norm_sup w s)
    (h2s : w (s 2) = norm_sup w s) (h3s : w (s 3) = norm_sup w s)
    (box_extension_bound : ¬ witt_congruence_pair D w s) (hz : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ s = bounded_height_framework.valuation_dichotomy_main.key_bound D w δ s)
    (h_matrix_eq : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ s = (min_pair_ratio w s * bounded_height_framework.valuation_dichotomy_main.pair_sup D w s) ^ 14) (eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w s = w (s 1 / s 3))
    (hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D w s = w (s 1 / s 3) * w (lam D s) ^ 7) (hL : w (lam D s) ≠ 0) :
    w (s 0 / s 3) * w (delta_symbol_half D δ (s 3 / s 1) (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7 := by
  have kernel_nonzero_3 := h_solution_exists.ne
  have quadratic_form_real_part_nonnegativity : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (kernel_nonzero_3 i)
  have hA : norm_sup w s ≠ 0 := by rw [← h3s]; exact quadratic_form_real_part_nonnegativity 3
  have h_num_ne_zero : 0 < norm_sup w s := zero_lt_iff.2 hA
  have hμ : w (s 1 / s 3) ≠ 0 := by rw [map_div₀]; exact div_ne_zero (quadratic_form_real_part_nonnegativity 1) (quadratic_form_real_part_nonnegativity 3)
  have h_log_height_nonneg_3 : min_pair_ratio w s * bounded_height_framework.valuation_dichotomy_main.pair_sup D w s ≠ 0 := by
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hep]; exact mul_ne_zero hμ (mul_ne_zero hμ (pow_ne_zero _ hL))
  have hz' : (min_pair_ratio w s * bounded_height_framework.valuation_dichotomy_main.pair_sup D w s) ^ 6 * bounded_height_framework.valuation_dichotomy_main.case_bound D w δ s ^ 8 ≤
      (min_pair_ratio w s * bounded_height_framework.valuation_dichotomy_main.pair_sup D w s) ^ 6 * (min_pair_ratio w s * bounded_height_framework.valuation_dichotomy_main.pair_sup D w s) ^ 8 := by
    rw [← pow_add, ← h_matrix_eq, hz]
    unfold bounded_height_framework.valuation_dichotomy_main.key_bound
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have mul_le_iff := (mul_le_mul_iff_right₀ (zero_lt_iff.2 (pow_ne_zero 6 h_log_height_nonneg_3))).1 hz'
  have hjs : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ s ≤ min_pair_ratio w s * bounded_height_framework.valuation_dichotomy_main.pair_sup D w s :=
    (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 mul_le_iff
  have h0 : w (s 0) ≠ norm_sup w s :=
    ne_of_lt (lt_of_le_of_lt height_zero_one_bound h1)
  have e0 : swap_last_two s 0 = s 2 := rfl
  have e1 : swap_last_two s 1 = s 3 := rfl
  have e2 : swap_last_two s 2 = s 0 := rfl
  have ratio_bilinear_derivation_difference : swap_last_two s 3 = s 1 := rfl
  have hle : ∀ j, w (s j) ≤ norm_sup w s := fun j =>
    Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ j)
  have hnA : norm_sup w (swap_last_two s) = norm_sup w s := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact (congrArg w e0).le.trans (hle 2)
      · exact (congrArg w e1).le.trans (hle 3)
      · exact (congrArg w e2).le.trans (hle 0)
      · exact (congrArg w ratio_bilinear_derivation_difference).le.trans (hle 1)
    · rw [← h3s, ← e1]
      exact Finset.le_sup (f := fun i => w (swap_last_two s i)) (Finset.mem_univ 1)
  unfold bounded_height_framework.valuation_dichotomy_main.case_bound at hjs
  rw [if_neg box_extension_bound, if_neg h0] at hjs
  unfold product_weight at hjs
  rw [hnA, eval2_homogeneous_scaling_compatible_embedding_lifting, hep, Fin.prod_univ_four, e0, e1, e2, ratio_bilinear_derivation_difference] at hjs
  have h4 : norm_sup w s ^ 4 = w (s 2 * s 3 ^ 3) := by
    rw [map_mul, map_pow, h2s, h3s, ← pow_succ']
  rw [h4, ← map_div₀] at hjs
  have hF : s 2 * s 3 * s 0 * s 1 * delta_symbol_half D δ (s 3 / s 1) (s 0 / s 1) ^ 7 / (s 2 * s 3 ^ 3) =
      s 0 / s 3 * delta_symbol_half D δ (s 3 / s 1) (s 0 / s 1) ^ 7 * (s 1 / s 3) := by
    have := kernel_nonzero_3 2
    have := kernel_nonzero_3 3
    field_simp
  rw [hF, map_mul, ← mul_assoc, mul_right_comm (w (s 1 / s 3)) (w (s 1 / s 3))] at hjs
  have hfin := (mul_le_mul_iff_left₀ (zero_lt_iff.2 hμ)).1 hjs
  rw [map_mul, map_pow] at hfin
  exact hfin

theorem approximate_additive_multiplicative {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : approximation_sequence 2 w δ) :
    (∀ a b, w (δ (a + b) - δ a - δ b) ≤ w 2 * max (w a) (w b)) ∧
    ∀ a b, w (δ (a * b) - a * δ b - b * δ a) ≤ w 2 * (w a * w b) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have := hap.add a b
    simpa only [Nat.cast_ofNat] using this
  · have := hap.mul a b
    simpa only [Nat.cast_ofNat] using this

theorem approximate_derivation_special_values {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : approximation_sequence 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  obtain ⟨bound_add_diophantine_approximation_bounds_7, hmul⟩ := approximate_additive_multiplicative hap
  have h0 : δ 0 = 0 := by
    have := hmul 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simpa using this
  have hm : w (δ (-1)) ≤ w 2 := by
    have := bound_add_diophantine_approximation_bounds_7 1 (-1)
    rw [add_neg_cancel, h0, w.map_neg 1, max_self, w.map_one, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact Valuation.map_sub_le _ (by rwa [Valuation.map_neg]) h1
  exact ⟨h0, h1, hm⟩

theorem approximate_derivation_neg {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : approximation_sequence 2 w δ) {g : F} (hg : g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (-g) / (-g) = δ g / g + e := by
  obtain ⟨-, -, hm⟩ := approximate_derivation_special_values hap
  have hY := (approximate_additive_multiplicative hap).2 (-1) g
  rw [w.map_neg 1, w.map_one, one_mul, neg_one_mul] at hY
  refine ⟨-(δ (-g) + δ g) / g, ?_, by field_simp; ring⟩
  have key : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have e : δ (-g) + δ g = (δ (-g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by ring
    rw [e]
    refine Valuation.map_add_le _ hY ?_
    rw [map_mul, mul_comm (w 2)]
    exact mul_le_mul' le_rfl hm
  rw [map_div₀, Valuation.map_neg]
  exact div_le_of_le_mul₀ zero_le' zero_le' key

theorem approximate_derivation_inverse {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : approximation_sequence 2 w δ) {g : F} (hg : g ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (1 / g) / (1 / g) = -(δ g / g) + e := by
  obtain ⟨-, h1, -⟩ := approximate_derivation_special_values hap
  have hY := (approximate_additive_multiplicative hap).2 g (1 / g)
  have hg1 : g * (1 / g) = 1 := mul_one_div_cancel hg
  have hw1 : w g * w (1 / g) = 1 := by rw [← map_mul, hg1, map_one]
  rw [hw1, mul_one, hg1] at hY
  refine ⟨δ (1 / g) / (1 / g) + δ g / g, ?_, by ring⟩
  have e : δ (1 / g) / (1 / g) + δ g / g = δ 1 - (δ 1 - g * δ (1 / g) - 1 / g * δ g) := by
    rw [div_div_eq_mul_div, div_one]; ring
  rw [e]
  exact Valuation.map_sub_le _ h1 hY

theorem approximate_derivation_product_log {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : approximation_sequence 2 w δ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ e, w e ≤ w 2 ∧ δ (a * b) / (a * b) = δ a / a + δ b / b + e := by
  have hY := (approximate_additive_multiplicative hap).2 a b
  refine ⟨(δ (a * b) - a * δ b - b * δ a) / (a * b), ?_, by field_simp; ring⟩
  rw [map_div₀, map_mul]
  exact div_le_of_le_mul₀ zero_le' zero_le' hY

theorem log_derivative_mul_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (a * b) = derivative_ratio_valuation_dichotomy_main D a + derivative_ratio_valuation_dichotomy_main D b := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem log_derivative_neg_and_inv {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g ∧ derivative_ratio_valuation_dichotomy_main D (1 / g) = -derivative_ratio_valuation_dichotomy_main D g := by
  refine ⟨by unfold derivative_ratio_valuation_dichotomy_main; rw [D.map_neg, neg_div_neg_eq], ?_⟩
  have h := log_derivative_mul_valuation_map_and_derivation_transfer D hg (one_div_ne_zero hg)
  rw [mul_one_div_cancel hg] at h
  have h1 : derivative_ratio_valuation_dichotomy_main D 1 = 0 := by unfold derivative_ratio_valuation_dichotomy_main; rw [D.map_one_eq_zero, zero_div]
  rw [h1] at h
  linear_combination -h

theorem symbol_expansion_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a b : F) :
    symbol D δ a b = δ a / a * derivative_ratio_valuation_dichotomy_main D b - δ b / b * derivative_ratio_valuation_dichotomy_main D a := by
  unfold symbol derivative_ratio_valuation_dichotomy_main
  ring


theorem valuation_bound_on_symbol_terms {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (delta_symbol_half D δ (-g) (-h) + delta_symbol_half D δ (1 / g) (h / g)) ≤ max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h)) ∧
    w (delta_symbol_half D δ (-g) h - delta_symbol_half D δ g h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  have log_height_division_bound : ∀ (x : F) (M : Γ), w x ≤ w 2 * M → w (x / 2) ≤ M := by
    intro x M hx
    rw [map_div₀]
    exact div_le_of_le_mul₀ zero_le' zero_le' (by rwa [mul_comm] at hx)
  have log_height_bound : ∀ (e x : F) (M : Γ), w e ≤ w 2 → w x ≤ M → w (e * x) ≤ w 2 * M := by
    intro e x M he hx
    rw [map_mul]
    exact mul_le_mul' he hx
  obtain ⟨e1, he1, l_ne_one⟩ := approximate_derivation_neg hap hg
  obtain ⟨e2, e2_intertwining, linear_le_tower⟩ := approximate_derivation_neg hap hh
  obtain ⟨ratio_bilinear_derivation_difference, h_ratio_bound_3, h_witness_21⟩ := approximate_derivation_inverse hap hg
  obtain ⟨bounded_height_and_index_main_implication, h_e_sq_le_iterate, h_norm_bound_5⟩ := approximate_derivation_product_log hap hh (one_div_ne_zero hg)
  obtain ⟨h_eq_image, h_log_deriv_inv⟩ := log_derivative_neg_and_inv D hg
  obtain ⟨surj_witness_2, -⟩ := log_derivative_neg_and_inv D hh
  have log_deriv_transfer := log_derivative_mul_valuation_map_and_derivation_transfer D hh (one_div_ne_zero hg)
  have h_vec_mul_zero : w (derivative_ratio_valuation_dichotomy_main D g) ≤ max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h)) := le_max_left _ _
  have h_le_maximal : w (derivative_ratio_valuation_dichotomy_main D h) ≤ max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h)) := le_max_right _ _
  constructor
  · unfold delta_symbol_half
    rw [← add_div]
    apply log_height_division_bound
    have key : symbol D δ (-g) (-h) + symbol D δ (1 / g) (h / g) =
        e1 * derivative_ratio_valuation_dichotomy_main D h - e2 * derivative_ratio_valuation_dichotomy_main D g + ratio_bilinear_derivation_difference * derivative_ratio_valuation_dichotomy_main D h + bounded_height_and_index_main_implication * derivative_ratio_valuation_dichotomy_main D g := by
      rw [div_eq_mul_one_div h g, symbol_expansion_valuation_map_and_derivation_transfer, symbol_expansion_valuation_map_and_derivation_transfer,
        l_ne_one, linear_le_tower, h_norm_bound_5, h_witness_21, log_deriv_transfer, h_log_deriv_inv, h_eq_image, surj_witness_2]
      ring
    rw [key]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · exact log_height_bound _ _ _ he1 h_le_maximal
    · exact log_height_bound _ _ _ e2_intertwining h_vec_mul_zero
    · exact log_height_bound _ _ _ h_ratio_bound_3 h_le_maximal
    · exact log_height_bound _ _ _ h_e_sq_le_iterate h_vec_mul_zero
  · unfold delta_symbol_half
    rw [← sub_div]
    apply log_height_division_bound
    have key : symbol D δ (-g) h - symbol D δ g h = e1 * derivative_ratio_valuation_dichotomy_main D h := by
      rw [symbol_expansion_valuation_map_and_derivation_transfer, symbol_expansion_valuation_map_and_derivation_transfer, l_ne_one, h_eq_image]
      ring
    rw [key]
    exact log_height_bound _ _ _ he1 le_rfl

theorem seventh_power_order {a b : Γ} (h : a ^ 7 < b ^ 7) : a < b := by
  by_contra hc
  exact absurd h (not_lt.2 (pow_le_pow_left₀ zero_le (not_lt.1 hc) 7))

theorem algebraic_inequality_seventh_power {α μ L T J x : Γ} (ratio_weight_le : α ≤ μ) (hμ : μ < 1) (hL : L ≠ 0)
    (hT : μ * L < T) (hB : α * T ^ 7 ≤ μ * L ^ 7) (left_kernel_of_one_minus_eps : α * J ^ 7 ≤ μ * L ^ 7)
    (hx : x ≤ J ∨ x ≤ T ∨ x ≤ L) : α * x ^ 2 < L * T := by
  have l_pos : 0 < L := zero_lt_iff.2 hL
  have hα1 : α < 1 := lt_of_le_of_lt ratio_weight_le hμ
  have top_val_lt_top : α * L < T := lt_of_le_of_lt (mul_le_mul_left ratio_weight_le L) hT
  have valuation_subring_integral_2 : 0 < T := lt_of_le_of_lt zero_le hT
  have supported_by_k : α * L ^ 2 < L * T := by
    calc α * L ^ 2 = (α * L) * L := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T * L := mul_lt_mul_of_pos_right top_val_lt_top l_pos
      _ = L * T := mul_comm _ _
  have h_case : α * T ^ 2 < L * T := by
    have alpha_in_extend : α * T < L := by
      apply seventh_power_order
      have reduction_coordinate_height_dichotomy : α ^ 6 * μ < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le hα1.le)) hμ
      calc (α * T) ^ 7 = α ^ 6 * (α * T ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ α ^ 6 * (μ * L ^ 7) := mul_le_mul_right hB _
        _ = (α ^ 6 * μ) * L ^ 7 := (mul_assoc _ _ _).symm
        _ < L ^ 7 := mul_lt_of_lt_one_left (pow_pos l_pos 7) reduction_coordinate_height_dichotomy
    calc α * T ^ 2 = (α * T) * T := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < L * T := mul_lt_mul_of_pos_right alpha_in_extend valuation_subring_integral_2
  have h_extra_2 : α * J ^ 2 < L * T := by
    apply seventh_power_order
    have boolean_component : (μ * L) ^ 7 < T ^ 7 := pow_lt_pow_left₀ hT zero_le (by norm_num)
    have h5 : α ^ 5 * μ ^ 2 ≤ μ ^ 7 := by
      calc α ^ 5 * μ ^ 2 ≤ μ ^ 5 * μ ^ 2 :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le ratio_weight_le 5) _
        _ = μ ^ 7 := (pow_add _ _ _).symm
    calc (α * J ^ 2) ^ 7 = α ^ 5 * (α * J ^ 7) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ α ^ 5 * (μ * L ^ 7) ^ 2 := mul_le_mul_right (pow_le_pow_left₀ zero_le left_kernel_of_one_minus_eps 2) _
      _ = (α ^ 5 * μ ^ 2) * L ^ 14 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ μ ^ 7 * L ^ 14 := mul_le_mul_left h5 _
      _ = (μ * L) ^ 7 * L ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < T ^ 7 * L ^ 7 := mul_lt_mul_of_pos_right boolean_component (pow_pos l_pos 7)
      _ = (L * T) ^ 7 := by rw [mul_pow, mul_comm]
  have mono : ∀ y, x ≤ y → α * y ^ 2 < L * T → α * x ^ 2 < L * T := fun y hy h =>
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left₀ zero_le hy 2) _) h
  rcases hx with h | h | h
  · exact mono _ h h_extra_2
  · exact mono _ h h_case
  · exact mono _ h supported_by_k


theorem valuation_bound_swapped_index {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q)
    (s : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D s) (h2 : w 2 < 1) (height_zero_one_bound : w (s 0) ≤ w (s 1))
      (h1 : w (s 1) < norm_sup w s)
    (h2s : w (s 2) = norm_sup w s) (h3s : w (s 3) = norm_sup w s)
    (hT : w (s 1 / s 3) * w (lam D s) < w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)))
    (hB : w (s 0 / s 3) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7)
    (left_kernel_of_one_minus_eps : w (s 0 / s 3) * w (delta_symbol_half D δ (s 3 / s 1) (s 0 / s 1)) ^ 7 ≤ w (s 1 / s 3) * w (lam D s) ^ 7)
      :
    w (s 0 / s 3 * specific_cross_term D δ q (s ∘ swap 0 2)) < w (lam D s) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) := by
  have kernel_nonzero_3 := h_solution_exists.ne
  set a := s 0 / s 3 with a_norm_sq
  set b := s 1 / s 3 with b_def_2
  have ha0 : a ≠ 0 := div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 3)
  have corollary_Q : b ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have is_homogeneous : lam D s = derivative_ratio_valuation_dichotomy_main D b := rfl
  have hom : ∀ x : F, derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := fun x => by
    unfold derivative_ratio_valuation_dichotomy_main; rw [map_neg, neg_div_neg_eq]
  have group_convolution_form : specific_cross_term D δ q (s ∘ swap 0 2) = submodule_x D δ q (-b) (-a) := by
    unfold specific_cross_term
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne, neg_div, a_norm_sq, b_def_2]
  have h3 : w (s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (kernel_nonzero_3 3)
  have ratio_weight_le : w a ≤ w b := by
    rw [a_norm_sq, b_def_2, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left height_zero_one_bound _
  have hμ : w b < 1 := by
    rw [b_def_2, map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le h1)).2 h1
  have hα0 : w a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  have h_t_pos_2 : 0 < w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) := lt_of_le_of_lt zero_le hT
  have hL : w (lam D s) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero] at hB
    have := le_antisymm hB zero_le
    rcases mul_eq_zero.1 this with h | h
    · exact hα0 h
    · exact h_t_pos_2.ne' (pow_eq_zero_iff (by norm_num) |>.1 h)
  rw [is_homogeneous] at hL hT hB left_kernel_of_one_minus_eps ⊢
  have hsq := fun x => @algebraic_inequality_seventh_power (w a) (w b) (w (derivative_ratio_valuation_dichotomy_main D b)) (w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)))
    (w (delta_symbol_half D δ (s 3 / s 1) (s 0 / s 1))) x ratio_weight_le hμ hL hT hB left_kernel_of_one_minus_eps
  have h_base_change_neg : w (derivative_ratio_valuation_dichotomy_main D a) ≤ w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) ∨ w (derivative_ratio_valuation_dichotomy_main D a) ≤ w (derivative_ratio_valuation_dichotomy_main D b) :=
    le_max_iff.1 (valuation_ratio_bounds D w s h_solution_exists (h2s.trans h3s.symm)).1
  have hJ' : w (delta_symbol_half D δ (-b) (-a)) ≤ w (delta_symbol_half D δ (s 3 / s 1) (s 0 / s 1)) ∨
      w (delta_symbol_half D δ (-b) (-a)) ≤ w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) ∨ w (delta_symbol_half D δ (-b) (-a)) ≤ w (derivative_ratio_valuation_dichotomy_main D b) := by
    obtain ⟨hF, -⟩ := valuation_bound_on_symbol_terms D w δ hap b a corollary_Q ha0
    have e1 : 1 / b = s 3 / s 1 := by rw [b_def_2, one_div_div]
    have e2 : a / b = s 0 / s 1 := by
      rw [a_norm_sq, b_def_2]; field_simp [kernel_nonzero_3 1, kernel_nonzero_3 3]
    rw [e1, e2] at hF
    have hs : delta_symbol_half D δ (-b) (-a) = (delta_symbol_half D δ (-b) (-a) + delta_symbol_half D δ (s 3 / s 1) (s 0 / s 1)) -
        delta_symbol_half D δ (s 3 / s 1) (s 0 / s 1) := by ring
    have hle : w (delta_symbol_half D δ (-b) (-a)) ≤ max (w (delta_symbol_half D δ (-b) (-a) + delta_symbol_half D δ (s 3 / s 1) (s 0 / s 1)))
        (w (delta_symbol_half D δ (s 3 / s 1) (s 0 / s 1))) :=
      calc w (delta_symbol_half D δ (-b) (-a)) = w ((delta_symbol_half D δ (-b) (-a) + delta_symbol_half D δ (s 3 / s 1) (s 0 / s 1)) -
            delta_symbol_half D δ (s 3 / s 1) (s 0 / s 1)) := congrArg w hs
        _ ≤ _ := w.map_sub _ _
    rcases le_max_iff.1 hle with h | h
    · rcases le_max_iff.1 (h.trans hF) with h' | h'
      · right; right; exact h'
      · rcases h_base_change_neg with h'' | h''
        · right; left; exact h'.trans h''
        · right; right; exact h'.trans h''
    · left; exact h
  have hq : ∀ g : F, w (q g / g ^ 2) ≤ 1 := fun g => by
    rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le
  rw [group_convolution_form]
  unfold submodule_x
  rw [hom, hom, mul_add, mul_add, mul_add]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ ?_) ?_) ?_
  · rw [map_mul, map_pow]; exact hsq _ hJ'
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (h_base_change_neg.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr h)))
  · rw [map_mul, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_left' (hq _)) _) ?_
    exact hsq _ (Or.inr (Or.inr le_rfl))
  · rw [map_mul, map_mul]
    rcases h_base_change_neg with h | h
    · calc w a * (w (derivative_ratio_valuation_dichotomy_main D b) * w (derivative_ratio_valuation_dichotomy_main D a)) ≤ w a * (w (derivative_ratio_valuation_dichotomy_main D b) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1))) :=
            mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (derivative_ratio_valuation_dichotomy_main D b) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) :=
            mul_lt_of_lt_one_left (mul_pos (zero_lt_iff.2 hL) h_t_pos_2) (lt_of_le_of_lt ratio_weight_le hμ)
    · calc w a * (w (derivative_ratio_valuation_dichotomy_main D b) * w (derivative_ratio_valuation_dichotomy_main D a)) ≤ w a * w (derivative_ratio_valuation_dichotomy_main D b) ^ 2 := by
            rw [sq]; exact mul_le_mul_right (mul_le_mul_right h _) _
        _ < w (derivative_ratio_valuation_dichotomy_main D b) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) := hsq _ (Or.inr (Or.inr le_rfl))

theorem valuation_equality_after_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D s)
    (h2 : w 2 < 1) (height_zero_one_bound : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < norm_sup w s)
    (h2s : w (s 2) = norm_sup w s) (h3s : w (s 3) = norm_sup w s)
    (hT : w (s 1 / s 3) * w (lam D s) < w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)))
    (h_j_bound_2 : w (s 0 / s 3 * specific_cross_term D δ q (s ∘ swap 0 2)) < w (lam D s) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1))) :
    w (s 0 * specific_cross_term D δ q (s ∘ swap 0 2) / s 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (s 1 / s 3) * weight_function_sum_of_ratios D s / s 2) =
      w (lam D s * derivative_ratio_valuation_dichotomy_main D (s 0 / s 1) / s 2) := by
  have kernel_nonzero_3 := h_solution_exists.ne
  have hN : norm_sup w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (kernel_nonzero_3 3)
  have h32 : w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hμ : w (s 1 / s 3) < 1 := by
    rw [map_div₀, h3s]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le' h1)).2 h1
  have ratio_weight_le : w (s 0 / s 3) ≤ w (s 1 / s 3) := by
    rw [map_div₀, map_div₀]; exact div_le_div_of_nonneg_right height_zero_one_bound zero_le'
  have hα : w (s 0 / s 3) < 1 := lt_of_le_of_lt ratio_weight_le hμ
  have h_cd_positive : 0 < w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) := lt_of_le_of_lt zero_le' hT
  obtain ⟨hB1, etale_lifting_3⟩ := valuation_ratio_bounds D w s h_solution_exists (h2s.trans h3s.symm)
  have alpha_in_extend : w (s 0 / s 3) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 3)) < w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) := by
    rcases max_choice (w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1))) (w (derivative_ratio_valuation_dichotomy_main D (s 1 / s 3))) with hm | hm
    · rw [hm] at hB1
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hB1) (mul_lt_of_lt_one_left h_cd_positive hα)
    · rw [hm] at hB1
      calc w (s 0 / s 3) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 3)) ≤ w (s 1 / s 3) * w (derivative_ratio_valuation_dichotomy_main D (s 1 / s 3)) :=
            mul_le_mul' ratio_weight_le hB1
        _ < _ := hT
  have h23 : w (derivative_ratio_valuation_dichotomy_main D (s 2 / s 3)) < w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) :=
    lt_of_le_of_lt etale_lifting_3 (max_lt alpha_in_extend hT)
  have h_length_bound_2 : w (weight_function_sum_of_ratios D s) = w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) := by
    unfold weight_function_sum_of_ratios; exact Valuation.map_add_eq_of_lt_left _ h23
  have hB : w (derivative_ratio_valuation_dichotomy_main D (s 1 / s 3) * weight_function_sum_of_ratios D s / s 2) = w (lam D s * derivative_ratio_valuation_dichotomy_main D (s 0 / s 1) / s 2) := by
    simp only [map_mul, map_div₀, h_length_bound_2]; rfl
  have hA : w (s 0 * specific_cross_term D δ q (s ∘ swap 0 2) / s 2 ^ 2) <
      w (lam D s * derivative_ratio_valuation_dichotomy_main D (s 0 / s 1) / s 2) := by
    have he1 : s 0 * specific_cross_term D δ q (s ∘ swap 0 2) / s 2 ^ 2 =
        s 0 / s 3 * specific_cross_term D δ q (s ∘ swap 0 2) * (s 3 / s 2) / s 2 := by
      field_simp [kernel_nonzero_3 2, kernel_nonzero_3 3]
    have pfaffian_as_determinant_of_submatrix : 0 < w (s 2) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (kernel_nonzero_3 2))
    have hl : w (s 0 * specific_cross_term D δ q (s ∘ swap 0 2) / s 2 ^ 2) =
        w (s 0 / s 3 * specific_cross_term D δ q (s ∘ swap 0 2)) / w (s 2) := by
      rw [he1, map_div₀, map_mul, h32, mul_one]
    have hr : w (lam D s * derivative_ratio_valuation_dichotomy_main D (s 0 / s 1) / s 2) =
        w (lam D s) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) / w (s 2) := by
      rw [map_div₀, map_mul]
    rw [hl, hr, div_lt_div_iff_of_pos_right pfaffian_as_determinant_of_submatrix]
    exact h_j_bound_2
  rw [Valuation.map_add_eq_of_lt_right _ (hB ▸ hA), hB]

theorem no_cancellation_case {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (s : Fin 4 → F)
    (h0 : w (s 0) < w (s 2)) (k_nonneg : w (s 0) < w (s 3)) (hnc : ¬ w (s 0 + s 1) < w (s 1)) :
    ∀ i, ¬ witt_congruence_pair D w (good_tuple_drop i s) := by
  intro i hN
  obtain ⟨-, h, -⟩ := hN
  fin_cases i
  · exact hnc (by simpa [good_tuple_drop] using h)
  · have h' : w (s 0 + s 2) < w (s 2) := by simpa [good_tuple_drop, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ h0] at h'; exact lt_irrefl _ h'
  · have h' : w (s 0 + s 3) < w (s 3) := by simpa [good_tuple_drop, Equiv.swap_apply_of_ne_of_ne] using h
    rw [Valuation.map_add_eq_of_lt_right _ k_nonneg] at h'; exact lt_irrefl _ h'

theorem valuation_bound_power_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D s) (h2 : w 2 < 1)
    (height_zero_one_bound : w (s 0) ≤ w (s 1)) (h1 : w (s 1) < norm_sup w s)
    (h2s : w (s 2) = norm_sup w s) (h3s : w (s 3) = norm_sup w s)
    (hnc : ¬ w (s 0 + s 1) < w (s 1)) (hT : w (s 1 / s 3) * w (lam D s) < w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)))
    (h_j_bound_2 : w (s 0 / s 3 * specific_cross_term D δ q (s ∘ swap 0 2)) < w (lam D s) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)))
    (hq : ∀ E, solution_form D w δ q s E → valuation_lt_r w s E ≤ w 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ s)
    (h_matrix_eq : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ s = (min_pair_ratio w s * bounded_height_framework.valuation_dichotomy_main.pair_sup D w s) ^ 14) (eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w s = w (s 1 / s 3))
    (hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D w s = w (s 1 / s 3) * w (lam D s) ^ 7) :
    w (s 0 / s 1 * ratio_over_lam D s ^ 7) ≤ w 2 ^ 7 * w (s 1 / s 3) ^ 4 / w (s 1 / s 3) ^ 3 := by
  have kernel_nonzero_3 := h_solution_exists.ne
  by_cases hL : lam D s = 0
  · have : ratio_over_lam D s = 0 := by unfold ratio_over_lam; rw [hL, div_zero]
    rw [this]; simp
  have hN : norm_sup w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (kernel_nonzero_3 3)
  have h_intro_14 : 0 < norm_sup w s := zero_lt_iff.2 hN
  have hlt : w (s 0) < norm_sup w s :=
    lt_of_le_of_lt height_zero_one_bound h1
  have hE : solution_form D w δ q s (s 0 * specific_cross_term D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
      derivative_ratio_valuation_dichotomy_main D (s 1 / s 3) * weight_function_sum_of_ratios D s / s 2) :=
    Or.inr ⟨no_cancellation_case D w s (h2s ▸ hlt) (h3s ▸ hlt) hnc,
      Or.inr ⟨hlt, h2s, h3s, rfl⟩⟩
  have pow_in_set := valuation_equality_after_bound D w δ q s h_solution_exists h2 height_zero_one_bound h1 h2s h3s hT h_j_bound_2
  have norm_sq_eq_x := hq _ hE
  rw [h_matrix_eq, eval2_homogeneous_scaling_compatible_embedding_lifting, hep] at norm_sq_eq_x
  unfold valuation_lt_r at norm_sq_eq_x
  have h32 : w (s 3 / s 2) = 1 := by
    rw [map_div₀, h2s, h3s, div_self hN]
  have hP : w ((∏ i, s i) ^ 2 * (s 0 * specific_cross_term D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
      derivative_ratio_valuation_dichotomy_main D (s 1 / s 3) * weight_function_sum_of_ratios D s / s 2) ^ 7 / s 0) =
      w (s 0 / s 1 * ratio_over_lam D s ^ 7) * w ((s 1 / s 3) ^ 3 * lam D s ^ 14) := by
    have e1 : w ((∏ i, s i) ^ 2 * (s 0 * specific_cross_term D δ q (s ∘ swap 0 2) / s 2 ^ 2 +
        derivative_ratio_valuation_dichotomy_main D (s 1 / s 3) * weight_function_sum_of_ratios D s / s 2) ^ 7 / s 0) =
        w ((∏ i, s i) ^ 2 * (lam D s * derivative_ratio_valuation_dichotomy_main D (s 0 / s 1) / s 2) ^ 7 / s 0) := by
      simp only [map_mul, map_div₀, map_pow, pow_in_set]
    have e2 : (∏ i, s i) ^ 2 * (lam D s * derivative_ratio_valuation_dichotomy_main D (s 0 / s 1) / s 2) ^ 7 / s 0 =
        s 0 / s 1 * ratio_over_lam D s ^ 7 * ((s 1 / s 3) ^ 3 * lam D s ^ 14) * (s 3 / s 2) ^ 5 := by
      unfold ratio_over_lam
      rw [Fin.prod_univ_four]
      field_simp [kernel_nonzero_3 0, kernel_nonzero_3 1, kernel_nonzero_3 2, kernel_nonzero_3 3, hL]
    rw [e1, e2, map_mul, map_pow, h32, one_pow, mul_one, map_mul]
  have hR : w 2 ^ 49 * (w (s 1 / s 3) * (w (s 1 / s 3) * w (lam D s) ^ 7)) ^ 14 =
      (w (2 ^ 7 * (s 1 / s 3) ^ 4 / (s 1 / s 3) ^ 3) * w ((s 1 / s 3) ^ 3 * lam D s ^ 14)) ^ 7 := by
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp [kernel_nonzero_3 1, kernel_nonzero_3 3]
  rw [hP, hR] at norm_sq_eq_x
  have hc : 0 < w ((s 1 / s 3) ^ 3 * lam D s ^ 14) := by
    refine zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ?_)
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3))) (pow_ne_zero _ hL)
  have h7 := le_of_pow_le_pow_left₀ (by norm_num) zero_le' norm_sq_eq_x
  have z_sub_x_ne_zero := le_of_mul_le_mul_right h7 hc
  simpa only [map_mul, map_div₀, map_pow] using z_sub_x_ne_zero

theorem main_valuation_inequality_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q)
    (s : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D s) (h2 : w 2 < 1) (height_zero_one_bound : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = norm_sup w s) (h3s : w (s 3) = norm_sup w s) (hcan : w (s 0 + s 1) < w (s 1)) :
    w (s 1 / s 3) * w (lam D s) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) ≤ max (w (normalized_cross_term D δ q s))
      (w ((s 0 + s 1) / s 3) ^ 2 *
      max (max (w (delta_symbol_half D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2) (w (derivative_ratio_valuation_dichotomy_main D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (derivative_ratio_valuation_dichotomy_main D ((s 0 + s 1) / s 3))))) := by
  have hs0 := h_solution_exists.ne 0
  have hs1 := h_solution_exists.ne 1
  have h_unit_valuation := h_solution_exists.ne 3
  have h_lc_nonzero : s 0 + s 1 ≠ 0 := h_solution_exists.off 0 1 (by decide)
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := h_solution_exists.eq; rw [Fin.sum_univ_four] at this; exact this
  have hc0 : s 1 / s 3 ≠ 0 := div_ne_zero hs1 h_unit_valuation
  have corollary_Q : (s 0 + s 1) / s 3 ≠ 0 := div_ne_zero h_lc_nonzero h_unit_valuation
  have hx1 : s 0 / s 1 + 1 ≠ 0 := by
    rw [div_add_one hs1]; exact div_ne_zero h_lc_nonzero hs1
  have h_comap_ideal : (s 0 + s 1) / s 3 = s 1 / s 3 * (s 0 / s 1 + 1) := by
    field_simp
  have hU : -s 1 / s 3 = -(s 1 / s 3) := neg_div _ _
  have h_val_bound_4 : derivative_ratio_valuation_dichotomy_main D (-s 1 / s 3) = lam D s := by
    unfold lam derivative_ratio_valuation_dichotomy_main; rw [hU, map_neg, neg_div_neg_eq]
  have h_param_power_bound : D ((s 0 + s 1) / s 3) =
      s 1 / s 3 * D (s 0 / s 1) + (s 0 / s 1 + 1) * D (s 1 / s 3) := by
    rw [h_comap_ideal, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero,
      add_zero]
  have hY : (s 0 + s 1) / s 3 * derivative_ratio_valuation_dichotomy_main D (-s 1 / s 3) *
      (derivative_ratio_valuation_dichotomy_main D ((s 0 + s 1) / s 3) - derivative_ratio_valuation_dichotomy_main D (-s 1 / s 3)) = lam D s * (s 1 / s 3) * D (s 0 / s 1) := by
    have key : ∀ c x e f : F, c ≠ 0 → x + 1 ≠ 0 →
        c * (x + 1) * (e / c) * ((c * f + (x + 1) * e) / (c * (x + 1)) - e / c) =
          e / c * c * f := by
      intro c x e f hc hx; field_simp; ring
    rw [h_val_bound_4]; unfold lam derivative_ratio_valuation_dichotomy_main; rw [h_param_power_bound, h_comap_ideal]
    exact key _ _ _ _ hc0 hx1
  have h_one_add_b_ne_zero_2 : 1 + (s 0 + s 1) / s 3 = -(s 2 / s 3) := by
    field_simp
    linear_combination hsum
  have hnA : norm_sup w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 h_unit_valuation
  have h_one_add : w (1 + (s 0 + s 1) / s 3) = 1 := by
    rw [h_one_add_b_ne_zero_2, Valuation.map_neg, map_div₀, h2s, h3s, div_self hnA]
  have h1b : 1 + (s 0 + s 1) / s 3 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at h_one_add; exact zero_ne_one h_one_add
  have hH : normalized_cross_term D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 =
      ((s 0 + s 1) / s 3) ^ 2 * submodule_x D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) +
        lam D s * (s 1 / s 3) * D (s 0 / s 1) := by
    rw [← hY]; unfold normalized_cross_term; dsimp only; exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)
  have hw01 : w (s 0) = w (s 1) := by
    by_contra kernel_nonzero_3
    exact absurd (w.map_add_eq_of_lt_right (lt_of_le_of_ne height_zero_one_bound kernel_nonzero_3)) (ne_of_lt hcan)
  have hwx : w (s 0 / s 1) = 1 := by
    rw [map_div₀, hw01, div_self ((Valuation.ne_zero_iff _).2 hs1)]
  have rep_zero_witness : D (s 0 / s 1) = s 0 / s 1 * derivative_ratio_valuation_dichotomy_main D (s 0 / s 1) := by
    unfold derivative_ratio_valuation_dichotomy_main; rw [mul_div_cancel₀ _ (div_ne_zero hs0 hs1)]
  have h_w_eq_ty : w (lam D s * (s 1 / s 3) * D (s 0 / s 1)) =
      w (s 1 / s 3) * w (lam D s) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) := by
    rw [rep_zero_witness, map_mul, map_mul, map_mul, hwx, one_mul, mul_comm (w (lam D s))]
  have v_le_bound_expr : w (lam D s * (s 1 / s 3) * D (s 0 / s 1)) ≤ max (w (normalized_cross_term D δ q s))
      (w (((s 0 + s 1) / s 3) ^ 2 * submodule_x D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3))) := by
    have e : lam D s * (s 1 / s 3) * D (s 0 / s 1) = normalized_cross_term D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 -
        ((s 0 + s 1) / s 3) ^ 2 * submodule_x D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) := by
      rw [hH]; ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le_max (le_of_eq ?_) le_rfl)
    rw [map_mul, map_pow, h_one_add, one_pow, mul_one]
  have integral_valued_implies_bounded_denominator : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg; rw [map_div₀, map_pow]; exact div_le_one_of_le₀ (hfr.bound g) zero_le'
  have hj : w (delta_symbol_half D δ (-(s 1 / s 3)) ((s 0 + s 1) / s 3)) ≤
      max (w (delta_symbol_half D δ (s 1 / s 3) ((s 0 + s 1) / s 3))) (w (derivative_ratio_valuation_dichotomy_main D ((s 0 + s 1) / s 3))) := by
    have h := (valuation_bound_on_symbol_terms D w δ hap (s 1 / s 3) ((s 0 + s 1) / s 3) hc0 corollary_Q).2
    rw [← sub_add_cancel (delta_symbol_half D δ (-(s 1 / s 3)) ((s 0 + s 1) / s 3))
      (delta_symbol_half D δ (s 1 / s 3) ((s 0 + s 1) / s 3))]
    exact (Valuation.map_add w _ _).trans
      (max_le (h.trans (le_max_right _ _)) (le_max_left _ _))
  have group_convolution_form : w (submodule_x D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3)) ≤
      max (max (w (delta_symbol_half D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2)
        (w (derivative_ratio_valuation_dichotomy_main D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (derivative_ratio_valuation_dichotomy_main D ((s 0 + s 1) / s 3)))) := by
    unfold submodule_x
    rw [h_val_bound_4, hU]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [map_pow]
      refine le_max_of_le_left ?_
      rcases le_total (w (delta_symbol_half D δ (s 1 / s 3) ((s 0 + s 1) / s 3)))
        (w (derivative_ratio_valuation_dichotomy_main D ((s 0 + s 1) / s 3))) with h | h
      · rw [max_eq_right h] at hj
        exact le_max_of_le_right (pow_le_pow_left₀ zero_le' hj 2)
      · rw [max_eq_left h] at hj
        exact le_max_of_le_left (pow_le_pow_left₀ zero_le' hj 2)
    · rw [map_mul, map_pow]
      refine le_max_of_le_left (le_max_of_le_right ?_)
      calc _ ≤ 1 * w (derivative_ratio_valuation_dichotomy_main D ((s 0 + s 1) / s 3)) ^ 2 :=
            mul_le_mul' (integral_valued_implies_bounded_denominator _ (neg_ne_zero.2 hc0)) le_rfl
        _ = _ := one_mul _
    · rw [map_mul, map_pow]
      refine le_max_of_le_right (le_max_of_le_left ?_)
      calc _ ≤ 1 * w (lam D s) ^ 2 := mul_le_mul' (integral_valued_implies_bounded_denominator _ corollary_Q) le_rfl
        _ = _ := one_mul _
    · rw [map_mul]
      exact le_max_of_le_right (le_max_right _ _)
  rw [← h_w_eq_ty]
  refine v_le_bound_expr.trans (max_le_max le_rfl ?_)
  rw [map_mul, map_pow]
  exact mul_le_mul' le_rfl group_convolution_form

theorem derivation_valuation_bound_valuation_map_and_derivation_transfer_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D s) (h2 : w 2 < 1) (height_zero_one_bound : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = norm_sup w s) (h3s : w (s 3) = norm_sup w s) (hcan : w (s 0 + s 1) < w (s 1)) :
    w (D ((s 0 + s 1) / s 3)) ≤ max (w (s 1 / s 3) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)))
      (w ((s 0 + s 1) / s 3) * w (lam D s)) := by
  have kernel_nonzero_3 := h_solution_exists.ne
  have hx : s 1 / s 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have hr : s 0 / s 1 ≠ 0 := div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 1)
  have hb : (s 0 + s 1) / s 3 = s 1 / s 3 * (s 0 / s 1 + 1) := by
    field_simp [kernel_nonzero_3 1, kernel_nonzero_3 3]
  have rep_zero_witness : D (s 1 / s 3) = s 1 / s 3 * lam D s := by
    unfold lam derivative_ratio_valuation_dichotomy_main; rw [mul_div_assoc', eq_div_iff hx, mul_comm]
  have norm_quotient_ge_one : D (s 0 / s 1) = s 0 / s 1 * derivative_ratio_valuation_dichotomy_main D (s 0 / s 1) := by
    unfold derivative_ratio_valuation_dichotomy_main; rw [mul_div_assoc', eq_div_iff hr, mul_comm]
  have h_param_power_bound : D ((s 0 + s 1) / s 3) =
      (s 0 + s 1) / s 3 * lam D s + s 1 / s 3 * (s 0 / s 1 * derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) := by
    rw [hb, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, add_zero, smul_eq_mul,
      smul_eq_mul, rep_zero_witness, ← norm_quotient_ge_one]
    ring
  have hr1 : w (s 0 / s 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ height_zero_one_bound zero_le
  rw [h_param_power_bound]
  refine le_trans (w.map_add _ _) (max_le ?_ ?_)
  · exact le_max_of_le_right (by rw [map_mul])
  · apply le_max_of_le_left
    rw [map_mul, map_mul]
    calc w (s 1 / s 3) * (w (s 0 / s 1) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)))
        ≤ w (s 1 / s 3) * (1 * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1))) :=
          mul_le_mul' le_rfl (mul_le_mul' hr1 le_rfl)
      _ = w (s 1 / s 3) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) := by rw [one_mul]

theorem combined_valuation_bounds_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D s) (h2 : w 2 < 1)
    (height_zero_one_bound : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = norm_sup w s) (h3s : w (s 3) = norm_sup w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hnn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w s < bounded_height_framework.valuation_dichotomy_main.pair_sup D w s)
    (h_matrix_eq : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ s = (min_pair_ratio w s * bounded_height_framework.valuation_dichotomy_main.pair_sup D w s) ^ 6 * bounded_height_framework.valuation_dichotomy_main.case_bound D w δ s ^ 8)
    (hlast : ((w (s 0 + s 1) / norm_sup w s) ^ 7 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w s ^ 2 / min_pair_ratio w s ^ 5) ^ 7 < bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ s)
    (hq : ∀ E, solution_form D w δ q s E → valuation_lt_r w s E ≤ w 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ s)
    (eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w s = w (s 1 / s 3)) (hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D w s = w (s 1 / s 3) * w (lam D s) ^ 7)
      (hL : w (lam D s) ≠ 0) (Θ : Γ)
    (hΘ : w (s 1 * sum_ratio_term D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3)) :
    w (normalized_cross_term D δ q s) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * w (s 1 / s 3) ^ 4 * w (lam D s) ^ 14 ∧
      w ((s 0 + s 1) / s 3) ^ 7 < Θ ^ 4 * w (s 1 / s 3) ^ 3 := by
  have kernel_nonzero_3 := h_solution_exists.ne
  have hA : norm_sup w s ≠ 0 := by rw [← h3s]; exact (Valuation.ne_zero_iff _).2 (kernel_nonzero_3 3)
  have hμ : w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 (div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3))
  have hw1 : w (s 1) = w (s 1 / s 3) * norm_sup w s := by
    rw [map_div₀, h3s, div_mul_cancel₀ _ hA]
  have hw0 : w (s 0) = w (s 1) := by
    have e : s 0 = (s 0 + s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have h13 : w (s 1) ≤ w (s 3) :=
    by rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have box_extension_bound : witt_congruence_pair D w s := ⟨hnn, hcan, lt_of_lt_of_le hcan h13⟩
  have hjs : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ s = w (s 1 / s 3) ^ 2 * norm_sup w s ^ 7 * w (sum_ratio_term D δ s) ^ 7 := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound
    rw [if_pos box_extension_bound, Fin.prod_univ_four, map_mul, map_pow, map_mul, map_mul, map_mul, hw0, hw1,
      h2s, h3s]
    field_simp
  have key : w (s 1 / s 3) * norm_sup w s ^ 2 * w (sum_ratio_term D δ s) ^ 2 = Θ * w (lam D s) ^ 2 := by
    rw [map_div₀, map_mul, hw1] at hΘ
    calc w (s 1 / s 3) * norm_sup w s ^ 2 * w (sum_ratio_term D δ s) ^ 2
        = (w (s 1 / s 3) * norm_sup w s * w (sum_ratio_term D δ s) / w (lam D s)) ^ 2 / w (s 1 / s 3) *
            w (lam D s) ^ 2 := by field_simp
      _ = Θ * w (s 1 / s 3) / w (s 1 / s 3) * w (lam D s) ^ 2 := by rw [hΘ]
      _ = Θ * w (lam D s) ^ 2 := by field_simp
  have total_rank_sum_eq : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ s = Θ ^ 28 * w (lam D s) ^ 98 := by
    rw [h_matrix_eq, eval2_homogeneous_scaling_compatible_embedding_lifting, hep, hjs]
    calc (w (s 1 / s 3) * (w (s 1 / s 3) * w (lam D s) ^ 7)) ^ 6 *
          (w (s 1 / s 3) ^ 2 * norm_sup w s ^ 7 * w (sum_ratio_term D δ s) ^ 7) ^ 8
        = (w (s 1 / s 3) * norm_sup w s ^ 2 * w (sum_ratio_term D δ s) ^ 2) ^ 28 * w (lam D s) ^ 42 := by
          field_simp
      _ = (Θ * w (lam D s) ^ 2) ^ 28 * w (lam D s) ^ 42 := by rw [key]
      _ = Θ ^ 28 * w (lam D s) ^ 98 := by field_simp
  have hμ0 : 0 < w (s 1 / s 3) := zero_lt_iff.2 hμ
  constructor
  · have hE := hq (normalized_cross_term D δ q s / s 0) (Or.inl ⟨box_extension_bound, rfl⟩)
    have norm_sq_eq_x : valuation_lt_r w s (normalized_cross_term D δ q s / s 0) = (w (normalized_cross_term D δ q s) ^ 7 / w (s 1 / s 3) ^ 4) ^ 7 := by
      unfold valuation_lt_r
      rw [Fin.prod_univ_four, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul,
        map_mul, hw0, hw1, h2s, h3s]
      field_simp
    rw [norm_sq_eq_x, total_rank_sum_eq] at hE
    have h_k_exists : (w (normalized_cross_term D δ q s) ^ 7 / w (s 1 / s 3) ^ 4) ^ 7 ≤
        (w 2 ^ 7 * Θ ^ 4 * w (lam D s) ^ 14) ^ 7 := by
      refine le_of_le_of_eq hE ?_
      field_simp
    have h7 := (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 h_k_exists
    rw [div_le_iff₀ (pow_pos hμ0 4)] at h7
    refine le_of_le_of_eq h7 ?_
    field_simp
  · rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hep, total_rank_sum_eq] at hlast
    have hβ : w ((s 0 + s 1) / s 3) = w (s 0 + s 1) / norm_sup w s := by rw [map_div₀, h3s]
    have hl' : (w ((s 0 + s 1) / s 3) ^ 7 / w (s 1 / s 3) ^ 3 * w (lam D s) ^ 14) ^ 7 <
        (Θ ^ 4 * w (lam D s) ^ 14) ^ 7 := by
      rw [hβ]
      refine lt_of_eq_of_lt ?_ (lt_of_lt_of_eq hlast ?_)
      · field_simp
      · field_simp
    have h7 := lt_of_pow_lt_pow_left₀ 7 zero_le' hl'
    have z_sub_x_ne_zero := lt_of_mul_lt_mul_right' h7
    rwa [div_lt_iff₀ (pow_pos hμ0 3)] at z_sub_x_ne_zero

theorem abstract_seventh_power_bound_valuation_map_and_derivation_transfer_3 (μ L T β J O H Θ c : Γ) (hμ0 : μ ≠ 0) (hμ1 : μ ≤ 1)
    (l_pos : L ≠ 0) (h_tl_upper_bound : T < L)
    (hI : μ * L * T ≤ max H (β ^ 2 * max (max (J ^ 2) (O ^ 2)) (max (L ^ 2) (L * O))))
    (left_kernel_of_one_minus_eps : β * O ≤ max (μ * T) (β * L)) (hK : H ^ 7 ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14)
    (hβ : β ^ 7 < Θ ^ 4 * μ ^ 3) (hΘ : β ^ 2 * J ^ 2 = Θ * μ * L ^ 2) (h_theta_le_mu : Θ ≤ μ) :
    T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
  have hμp : 0 < μ := zero_lt_iff.2 hμ0
  have hLp : 0 < L := zero_lt_iff.2 l_pos
  have hA : μ * T ≤ β ^ 2 * L → T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
    intro h
    have h1 : (μ * T) ^ 7 ≤ (β ^ 2 * L) ^ 7 := pow_le_pow_left₀ zero_le' h 7
    have h2 : (β ^ 7) ^ 2 ≤ (Θ ^ 4 * μ ^ 3) ^ 2 := pow_le_pow_left₀ zero_le' hβ.le 2
    have h3 : Θ ^ 8 * μ ^ 6 ≤ Θ ^ 7 * μ ^ 7 := by
      have := mul_le_mul_right h_theta_le_mu (Θ ^ 7 * μ ^ 6)
      rw [pow_succ Θ 7, pow_succ μ 6]
      calc Θ ^ 7 * Θ * μ ^ 6 = Θ ^ 7 * μ ^ 6 * Θ := mul_right_comm _ _ _
        _ ≤ Θ ^ 7 * μ ^ 6 * μ := this
        _ = Θ ^ 7 * (μ ^ 6 * μ) := mul_assoc _ _ _
    have h4 : μ ^ 7 * T ^ 7 ≤ μ ^ 7 * (Θ ^ 7 * L ^ 7) := by
      calc μ ^ 7 * T ^ 7 = (μ * T) ^ 7 := (mul_pow _ _ _).symm
        _ ≤ (β ^ 2 * L) ^ 7 := h1
        _ = (β ^ 7) ^ 2 * L ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ (Θ ^ 4 * μ ^ 3) ^ 2 * L ^ 7 := mul_le_mul_left h2 _
        _ = Θ ^ 8 * μ ^ 6 * L ^ 7 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ Θ ^ 7 * μ ^ 7 * L ^ 7 := mul_le_mul_left h3 _
        _ = μ ^ 7 * (Θ ^ 7 * L ^ 7) := by rw [mul_comm (Θ ^ 7), mul_assoc]
    have h5 := (mul_le_mul_iff_right₀ (pow_pos hμp 7)).1 h4
    exact h5.trans (mul_le_mul_left (le_max_right _ _) _)
  have hL2 : μ * L * T ≤ β ^ 2 * L ^ 2 →
      T ^ 7 ≤ max (c ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7) * L ^ 7 := by
    intro h
    apply hA
    apply (mul_le_mul_iff_right₀ hLp).1
    calc L * (μ * T) = μ * L * T := by ac_rfl
      _ ≤ β ^ 2 * L ^ 2 := h
      _ = L * (β ^ 2 * L) := by rw [pow_two L]; ac_rfl
  have one_le_exp_beta : β < 1 := by
    have h7 : β ^ 7 < 1 := by
      calc β ^ 7 < Θ ^ 4 * μ ^ 3 := hβ
        _ ≤ 1 * 1 := mul_le_mul' (pow_le_one₀ zero_le' (h_theta_le_mu.trans hμ1))
            (pow_le_one₀ zero_le' hμ1)
        _ = 1 := one_mul 1
    by_contra hc
    exact absurd (one_le_pow₀ (not_lt.1 hc) : 1 ≤ β ^ 7) (not_le.2 h7)
  rcases eq_or_ne T 0 with hT | hT
  · rw [hT, zero_pow (by norm_num)]
    exact zero_le'
  have h_cd_positive : 0 < T := zero_lt_iff.2 hT
  rcases le_max_iff.1 hI with hH | hM
  · refine le_trans ?_ (mul_le_mul_left (le_max_left _ _) _)
    have h1 : (μ * L * T) ^ 7 ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14 :=
      (pow_le_pow_left₀ zero_le' hH 7).trans hK
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hμp 3)]
    apply (mul_le_mul_iff_left₀ (mul_pos (pow_pos hμp 4) (pow_pos hLp 7))).1
    calc T ^ 7 * μ ^ 3 * (μ ^ 4 * L ^ 7) = (μ * L * T) ^ 7 := by
          rw [mul_pow, mul_pow, show μ ^ 7 = μ ^ 3 * μ ^ 4 by rw [← pow_add]]
          simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ c ^ 7 * Θ ^ 4 * μ ^ 4 * L ^ 14 := h1
      _ = c ^ 7 * Θ ^ 4 * L ^ 7 * (μ ^ 4 * L ^ 7) := by
          rw [show L ^ 14 = L ^ 7 * L ^ 7 by rw [← pow_add]]
          ac_rfl
  rcases max_choice (max (J ^ 2) (O ^ 2)) (max (L ^ 2) (L * O)) with h | h <;> rw [h] at hM
  · rcases max_choice (J ^ 2) (O ^ 2) with h' | h' <;> rw [h'] at hM
    · rw [hΘ] at hM
      have h1 : μ * L * T ≤ μ * L * (Θ * L) := by
        calc μ * L * T ≤ Θ * μ * L ^ 2 := hM
          _ = μ * L * (Θ * L) := by rw [pow_two]; ac_rfl
      have hT' := (mul_le_mul_iff_right₀ (mul_pos hμp hLp)).1 h1
      calc T ^ 7 ≤ (Θ * L) ^ 7 := pow_le_pow_left₀ zero_le' hT' 7
        _ = Θ ^ 7 * L ^ 7 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_left (le_max_right _ _) _
    · rcases le_max_iff.1 left_kernel_of_one_minus_eps with hO | hO
      · exfalso
        have h1 : μ * T * L ≤ μ * T * (μ * T) := by
          calc μ * T * L = μ * L * T := mul_right_comm _ _ _
            _ ≤ β ^ 2 * O ^ 2 := hM
            _ = (β * O) ^ 2 := (mul_pow _ _ _).symm
            _ ≤ (μ * T) ^ 2 := pow_le_pow_left₀ zero_le' hO 2
            _ = μ * T * (μ * T) := pow_two _
        have h2 := (mul_le_mul_iff_right₀ (mul_pos hμp h_cd_positive)).1 h1
        have h3 : μ * T ≤ T := mul_le_of_le_one_left' hμ1
        exact lt_irrefl L ((h2.trans h3).trans_lt h_tl_upper_bound)
      · apply hL2
        calc μ * L * T ≤ β ^ 2 * O ^ 2 := hM
          _ = (β * O) ^ 2 := (mul_pow _ _ _).symm
          _ ≤ (β * L) ^ 2 := pow_le_pow_left₀ zero_le' hO 2
          _ = β ^ 2 * L ^ 2 := mul_pow _ _ _
  · rcases max_choice (L ^ 2) (L * O) with h' | h' <;> rw [h'] at hM
    · exact hL2 hM
    · have h_degree_bound_6 : μ * T ≤ β * (β * O) := by
        apply (mul_le_mul_iff_right₀ hLp).1
        calc L * (μ * T) = μ * L * T := by ac_rfl
          _ ≤ β ^ 2 * (L * O) := hM
          _ = L * (β * (β * O)) := by rw [pow_two]; ac_rfl
      rcases le_max_iff.1 left_kernel_of_one_minus_eps with hO | hO
      · exfalso
        have h1 : μ * T ≤ β * (μ * T) := h_degree_bound_6.trans (mul_le_mul_right hO β)
        have h2 : β * (μ * T) < μ * T := mul_lt_of_lt_one_left (mul_pos hμp h_cd_positive) one_le_exp_beta
        exact lt_irrefl _ (h1.trans_lt h2)
      · apply hA
        calc μ * T ≤ β * (β * O) := h_degree_bound_6
          _ ≤ β * (β * L) := mul_le_mul_right hO β
          _ = β ^ 2 * L := by rw [pow_two, mul_assoc]

theorem final_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D s) (h2 : w 2 < 1)
    (height_zero_one_bound : w (s 0) ≤ w (s 1))
    (h2s : w (s 2) = norm_sup w s) (h3s : w (s 3) = norm_sup w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hL : w (lam D s) ≠ 0)
    (hT : w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) < w (lam D s))
    (hI : w (s 1 / s 3) * w (lam D s) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) ≤ max (w (normalized_cross_term D δ q s))
      (w ((s 0 + s 1) / s 3) ^ 2 *
      max (max (w (delta_symbol_half D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2) (w (derivative_ratio_valuation_dichotomy_main D ((s 0 + s 1) / s 3)) ^ 2))
        (max (w (lam D s) ^ 2) (w (lam D s) * w (derivative_ratio_valuation_dichotomy_main D ((s 0 + s 1) / s 3))))))
    (left_kernel_of_one_minus_eps : w (D ((s 0 + s 1) / s 3)) ≤ max (w (s 1 / s 3) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)))
      (w ((s 0 + s 1) / s 3) * w (lam D s))) (Θ : Γ)
    (hK : w (normalized_cross_term D δ q s) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * w (s 1 / s 3) ^ 4 * w (lam D s) ^ 14)
    (hβ : w ((s 0 + s 1) / s 3) ^ 7 < Θ ^ 4 * w (s 1 / s 3) ^ 3)
    (hΘ : w (s 1 * sum_ratio_term D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3)) (h_theta_le_mu : Θ ≤ w (s 1 / s 3)) :
    w (s 0 / s 1 * ratio_over_lam D s ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (s 1 / s 3) ^ 3) (Θ ^ 7) := by
  have kernel_nonzero_3 := h_solution_exists.ne
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 i)
  have hs1 : s 1 ≠ 0 := kernel_nonzero_3 1
  have h_unit_valuation : s 3 ≠ 0 := kernel_nonzero_3 3
  have is_homogeneous : lam D s ≠ 0 := (Valuation.ne_zero_iff w).1 hL
  have hs0 : w (s 0) = w (s 1) := by
    apply le_antisymm height_zero_one_bound
    have e : s 1 = (s 0 + s 1) - s 0 := by ring
    have hm : w (s 1) ≤ max (w (s 0 + s 1)) (w (s 0)) := by
      rw [e]
      conv_rhs => rw [← e]
      exact Valuation.map_sub _ _ _
    rcases le_max_iff.1 hm with h | h
    · exact absurd h (not_le.2 hcan)
    · exact h
  have hμ0 : w (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (div_ne_zero hs1 h_unit_valuation)
  have hμ1 : w (s 1 / s 3) ≤ 1 := by
    have hA : 0 < norm_sup w s := by rw [← h3s]; exact zero_lt_iff.2 (hw 3)
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h_tl_upper_bound : w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) < w (lam D s) := hT
  have hJ' : w ((s 0 + s 1) / s 3) * w (derivative_ratio_valuation_dichotomy_main D ((s 0 + s 1) / s 3)) ≤
      max (w (s 1 / s 3) * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1))) (w ((s 0 + s 1) / s 3) * w (lam D s)) := by
    have hb : (s 0 + s 1) / s 3 ≠ 0 := div_ne_zero (h_solution_exists.off 0 1 (by decide)) h_unit_valuation
    have e : (s 0 + s 1) / s 3 * derivative_ratio_valuation_dichotomy_main D ((s 0 + s 1) / s 3) = D ((s 0 + s 1) / s 3) := by
      unfold derivative_ratio_valuation_dichotomy_main
      exact mul_div_cancel₀ _ hb
    rw [← map_mul, e]
    exact left_kernel_of_one_minus_eps
  have coeff_zero_eq_3 : w ((s 0 + s 1) / s 3) ^ 2 * w (delta_symbol_half D δ (s 1 / s 3) ((s 0 + s 1) / s 3)) ^ 2 =
      Θ * w (s 1 / s 3) * w (lam D s) ^ 2 := by
    have e : s 1 * sum_ratio_term D δ s / lam D s =
        (s 0 + s 1) / s 3 * delta_symbol_half D δ (s 1 / s 3) ((s 0 + s 1) / s 3) / lam D s := by
      unfold sum_ratio_term
      field_simp
    rw [e, map_div₀, map_mul, div_pow, div_eq_iff (pow_ne_zero 2 hL), mul_pow] at hΘ
    exact hΘ
  have hgoal : w (s 0 / s 1 * ratio_over_lam D s ^ 7) = w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) ^ 7 / w (lam D s) ^ 7 := by
    rw [map_mul, map_pow, map_div₀ w (s 0), hs0, div_self (hw 1), one_mul, ratio_over_lam, map_div₀,
      div_pow]
  rw [hgoal, div_le_iff₀ (pow_pos (zero_lt_iff.2 hL) 7)]
  exact abstract_seventh_power_bound_valuation_map_and_derivation_transfer_3 _ _ _ _ _ _ _ Θ (w 2) hμ0 hμ1 hL h_tl_upper_bound hI hJ' hK hβ coeff_zero_eq_3 h_theta_le_mu



theorem log_derivative_strictly_less_than_lam {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D s) (h2 : w 2 < 1)
    (height_zero_one_bound : w (s 0) ≤ w (s 1)) (h2s : w (s 2) = norm_sup w s) (h3s : w (s 3) = norm_sup w s)
    (hcan : w (s 0 + s 1) < w (s 1)) (hnn : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w s < min_pair_ratio w s ^ 2 * bounded_height_framework.valuation_dichotomy_main.pair_sup D w s) :
    w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) < w (lam D s) := by
  have kernel_nonzero_3 := h_solution_exists.ne
  obtain ⟨eval2_homogeneous_scaling_compatible_embedding_lifting, -, h_sigma_prop, -⟩ := upper_bound_case D w s h_solution_exists h2 height_zero_one_bound h2s h3s
  obtain ⟨hep, -, -⟩ := exact_value_case D w s h_solution_exists h2 height_zero_one_bound h2s h3s hnn
  have hw0 : w (s 0) = w (s 1) := by
    have e : s 0 = (s 0 + s 1) + -s 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right, Valuation.map_neg]
    rwa [Valuation.map_neg]
  have hα : w (s 0 / s 3) = w (s 1 / s 3) := by rw [map_div₀, map_div₀, hw0]
  have h_kr_delta_bound : pp D w s 0 1 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w s := le_max_left _ _
  have h := lt_of_le_of_lt h_kr_delta_bound hnn
  rw [h_sigma_prop, eval2_homogeneous_scaling_compatible_embedding_lifting, hep, hα] at h
  have hA : 0 < norm_sup w s := by rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (kernel_nonzero_3 3))
  have hμ0 : 0 < w (s 1 / s 3) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)))
  have hμ1 : w (s 1 / s 3) ≤ 1 := by
    rw [map_div₀, h3s, div_le_iff₀ hA, one_mul]
    exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
  have h' : w (s 1 / s 3) ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) ^ 7 <
      w (s 1 / s 3) ^ 2 * (w (s 1 / s 3) * w (lam D s) ^ 7) := by
    simpa only [pow_two] using h
  have h7 := (mul_lt_mul_iff_right₀ (pow_pos hμ0 2)).1 h'
  exact seventh_power_order (h7.trans_le (mul_le_of_le_one_left' hμ1))

theorem perm_invariance_of_valuation_bounds {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (hS : nonzero_symmetric_valuation) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hfr : q_add_mul_structure w δ q)
    (σ : Perm (Fin 4)) (h_last_component_3 : main_arithmetic_geometry_results D w δ q u)
    (hq : ∀ (τ : Perm (Fin 4)) E, solution_form D w δ q (u ∘ τ) E → valuation_lt_r w (u ∘ τ) E ≤ w 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u) :
    bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) ∧ main_arithmetic_geometry_results D w δ q (u ∘ σ) ∧
    (∀ E, solution_form D w δ q (u ∘ σ) E → valuation_lt_r w (u ∘ σ) E ≤ w 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ (u ∘ σ)) ∧
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ σ) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ∧ norm_sup w (u ∘ σ) = norm_sup w u := by
  have hR : bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ (u ∘ σ) = bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u := (hS K F D u hu w δ q h2 hap hfr).2.1 σ
  refine ⟨condition_invariant_under_perm_valuation_map_and_derivation_transfer hu σ, fun τ E hE => ?_, fun E hE => ?_,
    perm_invariant_valuation_map_and_derivation_transfer D w u σ, valuation_index_invariant_under_perm w u σ⟩
  · rw [hR]; exact h_last_component_3 (σ * τ) E hE
  · rw [hR]; exact hq σ E hE

theorem sorted_permutation_existence {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) (b : Fin 4 → F)
    (hb : b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)]) :
    ∃ σ : Perm (Fin 4), b = u ∘ σ ∧ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w b = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u ∧ w (b 0) ≤ w (b 1) ∧
      w (b 2 + b 3) = w (u 0 + u 1) ∧ w (lam D b) = w (lam D (sorted_index_map w u)) := by
  obtain ⟨π, hπ, perm_valuation_pair, h_prime_cases⟩ := pairwise_swap_exists w u
  obtain ⟨quad_eq_three_q, h_s2_le, h_kr_delta_bound, h_lc_index_le_m⟩ := sorted_permutation_valuation_property w u
  have h_sorted_eq : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (sorted_index_map w u) = bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w u := by
    unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
    rw [hπ, pp_permutation_equivariance_valuation_map_and_derivation_transfer, pp_permutation_equivariance_valuation_map_and_derivation_transfer]
    rcases perm_valuation_pair with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h_prime_cases with ⟨c, d⟩ | ⟨c, d⟩ <;>
      simp only [a, b, c, d, pp_symmetry_valuation_map_and_derivation_transfer D w u 1 0,
        pp_symmetry_valuation_map_and_derivation_transfer D w u 3 2]
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have h_pp_bound_4 : sorted_index_map w u 0 + sorted_index_map w u 1 = u 0 + u 1 := by
    rcases quad_eq_three_q with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  have sum_negation : sorted_index_map w u 2 + sorted_index_map w u 3 = u 2 + u 3 := by
    rcases h_s2_le with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]; ring
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · refine ⟨π, hπ, h_sorted_eq, h_kr_delta_bound, ?_, rfl⟩
    rw [sum_negation, hsum, Valuation.map_neg]
  · set ρ : Perm (Fin 4) := swap 0 2 * swap 1 3 with hρ
    have norm_sup_smooth_eq : swap_last_two (sorted_index_map w u) = sorted_index_map w u ∘ ρ := by
      funext i
      fin_cases i <;> rfl
    have kernel_nonzero_3 := (condition_invariant_under_perm_valuation_map_and_derivation_transfer hu π).ne
    rw [← hπ] at kernel_nonzero_3
    refine ⟨π * ρ, by rw [norm_sup_smooth_eq, hπ]; rfl, ?_, h_lc_index_le_m, ?_, ?_⟩
    · have h_scaled_variance : ρ 0 = 2 ∧ ρ 1 = 3 ∧ ρ 2 = 0 ∧ ρ 3 = 1 := by rw [hρ]; decide
      obtain ⟨e0, e1, e2, ratio_bilinear_derivation_difference⟩ := h_scaled_variance
      rw [norm_sup_smooth_eq, ← h_sorted_eq]
      unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
      rw [pp_permutation_equivariance_valuation_map_and_derivation_transfer, pp_permutation_equivariance_valuation_map_and_derivation_transfer, e0, e1, e2,                           ratio_bilinear_derivation_difference]
      exact max_comm _ _
    · show w (sorted_index_map w u 0 + sorted_index_map w u 1) = _
      rw [h_pp_bound_4]
    · rw [one_d_propagation.lam_swap_antisymmetry D _ (kernel_nonzero_3 1) (kernel_nonzero_3 3), Valuation.map_neg]

theorem valuation_ratio_upper_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (s : Fin 4 → F)
    (h_solution_exists : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D s) (hS : nonzero_symmetric_valuation) (hTi : order_degree_valuation_bound) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ)
    (hfr : q_add_mul_structure w δ q) (h_main_arithmetic : main_arithmetic_geometry_results D w δ q s) (h_sorted_eq : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w s < bounded_height_framework.valuation_dichotomy_main.pair_sup D w s)
    (q_in_set : ∀ E, solution_form D w δ q s E → valuation_lt_r w s E ≤ w 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ s)
    (height_zero_one_bound : w (s 0) ≤ w (s 1)) (h2s : w (s 2) = norm_sup w s) (h3s : w (s 3) = norm_sup w s)
    (hL : w (lam D s) ≠ 0) (Θ : Γ)
    (hΘ : if w (s 0 + s 1) < w (s 1) then
      w (s 1 * sum_ratio_term D δ s / lam D s) ^ 2 = Θ * w (s 1 / s 3) else w (s 1 / s 3) = Θ)
    (h_theta_le_mu : Θ ≤ w (s 1 / s 3)) (mf_height_exponent_bound : Θ < 1) :
    w (s 0 / s 1 * ratio_over_lam D s ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (s 1 / s 3) ^ 3) (Θ ^ 7) := by
  have kernel_nonzero_3 := h_solution_exists.ne
  obtain ⟨analytic_approx, iterated_tower_bounds_2, implies_chain_step⟩ := hTi K F D s h_solution_exists w δ q h2 hap hfr h_main_arithmetic h_sorted_eq
  obtain ⟨hep, eval2_homogeneous_scaling_compatible_embedding_lifting, hB⟩ := exact_value_case D w s h_solution_exists h2 height_zero_one_bound h2s h3s analytic_approx
  split_ifs at hΘ with hcan
  · have h13 : w (s 1) ≤ w (s 3) := by
      rw [h3s]; exact Finset.le_sup (f := fun i => w (s i)) (Finset.mem_univ 1)
    have box_extension_bound : witt_congruence_pair D w s := ⟨h_sorted_eq, hcan, lt_of_lt_of_le hcan h13⟩
    obtain ⟨hR, -, -, hlast⟩ := implies_chain_step box_extension_bound
    obtain ⟨hK1, hK2⟩ := combined_valuation_bounds_valuation_map_and_derivation_transfer D w δ q s h_solution_exists h2 height_zero_one_bound h2s h3s
      hcan h_sorted_eq hR hlast q_in_set eval2_homogeneous_scaling_compatible_embedding_lifting hep hL Θ hΘ
    have hI := main_valuation_inequality_valuation_map_and_derivation_transfer D w δ q hap hfr s h_solution_exists h2 height_zero_one_bound h2s h3s hcan
    have left_kernel_of_one_minus_eps := derivation_valuation_bound_valuation_map_and_derivation_transfer_2 D w s h_solution_exists h2 height_zero_one_bound h2s h3s hcan
    have hT := log_derivative_strictly_less_than_lam D w s h_solution_exists h2 height_zero_one_bound h2s h3s hcan analytic_approx
    exact final_valuation_bound D w δ q s h_solution_exists h2 height_zero_one_bound h2s h3s hcan hL hT hI left_kernel_of_one_minus_eps Θ hK1 hK2 hΘ h_theta_le_mu
  · subst hΘ
    have h1 : w (s 1) < norm_sup w s := by
      have hA : 0 < norm_sup w s := by
        rw [← h3s]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (kernel_nonzero_3 3))
      have := mf_height_exponent_bound
      rwa [map_div₀, h3s, div_lt_one₀ hA] at this
    by_cases hT : w (derivative_ratio_valuation_dichotomy_main D (s 0 / s 1)) ≤ w (s 1 / s 3) * w (lam D s)
    · exact le_trans (valuation_ratio_seventh_power_bound D w s height_zero_one_bound kernel_nonzero_3 hL hT) (le_max_right _ _)
    · replace hT := not_le.1 hT
      have box_extension_bound : ¬ witt_congruence_pair D w s := fun h => hcan h.2.1
      obtain ⟨-, hR⟩ := iterated_tower_bounds_2 box_extension_bound
      have hz := (hS K F D s h_solution_exists w δ q h2 hap hfr).2.2 h_sorted_eq
      have left_kernel_of_one_minus_eps := cross_term_inequality D w δ s h_solution_exists h2 height_zero_one_bound h1 h2s h3s box_extension_bound hz hR eval2_homogeneous_scaling_compatible_embedding_lifting hep hL
      have aeval_homogeneous_scaling_span_integrality_transcendence := valuation_bound_swapped_index D w δ q hap hfr s h_solution_exists h2 height_zero_one_bound h1 h2s h3s hT hB left_kernel_of_one_minus_eps
      exact le_trans (valuation_bound_power_valuation_map_and_derivation_transfer D w δ q s h_solution_exists h2 height_zero_one_bound h1 h2s h3s hcan hT aeval_homogeneous_scaling_span_integrality_transcendence q_in_set hR eval2_homogeneous_scaling_compatible_embedding_lifting
        hep) (le_max_left _ _)


theorem sorted_valuation_ratio_bound : bounded_by_power_set → type_c fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), one_condition_def D w δ q u L Θ → ∀ b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)], w (b 3) = norm_sup w b →
      w (b 0 / b 1 * ratio_over_lam D b ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (b 1 / b 3) ^ 3) (Θ ^ 7) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb b_norm_bound
  obtain ⟨hsum, h_pow_le_3⟩ := valuation_bound_and_identity hG K F D u hu w δ q L Θ h
  obtain ⟨h_theta_le_mu, hΘ⟩ := h_pow_le_3 b hb b_norm_bound
  obtain ⟨h2, hap, hfr, h_last_component_3, hq, hnn, hL, l_pos, -, -, -, -, mf_height_exponent_bound⟩ := h
  have hS : nonzero_symmetric_valuation := hG.1.2.1
  have hTi : order_degree_valuation_bound := hG.1.2.2.2.2.2
  obtain ⟨σ, hσ, h_dot_product_nonneg_2, hb01, diff_lt_norm_pow, h_log_house_bound_4⟩ := sorted_permutation_existence D w u hu b hb
  subst hσ
  obtain ⟨relation_propagation_result, h_exists_5, hqb, h_obtain_var, h_last_6⟩ :=
    perm_invariance_of_valuation_bounds D w δ q u hu hS h2 hap hfr σ h_last_component_3 hq
  have h2b : w ((u ∘ σ) 2) = norm_sup w (u ∘ σ) := by
    have hlt : w ((u ∘ σ) 2 + (u ∘ σ) 3) < w (-((u ∘ σ) 3)) := by
      rw [diff_lt_norm_pow, Valuation.map_neg, b_norm_bound, h_last_6]; exact hsum
    have e : (u ∘ σ) 2 = ((u ∘ σ) 2 + (u ∘ σ) 3) + -((u ∘ σ) 3) := by ring
    rw [e, w.map_add_eq_of_lt_right hlt, Valuation.map_neg, b_norm_bound]
  have h_sorted_eq : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (u ∘ σ) < bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ σ) := by rw [h_dot_product_nonneg_2, h_obtain_var]; exact hnn
  exact valuation_ratio_upper_bound D w δ q (u ∘ σ) relation_propagation_result hS hTi h2 hap hfr h_exists_5 h_sorted_eq hqb hb01 h2b b_norm_bound
    (by rw [h_log_house_bound_4, hL]; exact l_pos) Θ hΘ h_theta_le_mu mf_height_exponent_bound

theorem delta_neg_one_valuation_bound_valuation_map_and_derivation_transfer {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : approximation_sequence 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h1 := h.add 1 (-1)
  rw [add_neg_cancel, one_d_propagation.approximate_derivation_sends_zero_to_zero h, Valuation.map_neg, map_one,
    max_self, mul_one, Nat.cast_ofNat] at h1
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact w.map_sub_le (by rw [Valuation.map_neg]; exact h1) (one_d_propagation.additive_map_one_valuation_bound h)

theorem antisymmetric_diff_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : approximation_sequence 2 w δ) (exists_lift_with_decomposition : w 2 ≠ 0)
    {g x : F} (hg : g ≠ 0) (hx : x ≠ 0) :
    w (delta_symbol_half D δ g (-x) - delta_symbol_half D δ g x) ≤ w (derivative_ratio_valuation_dichotomy_main D g) := by
  have h2 : (2 : F) ≠ 0 := fun e => exists_lift_with_decomposition (by rw [e, map_zero])
  have hm : w (δ (-x) + δ x - x * δ (-1)) ≤ w 2 * w x := by
    have := h.mul (-1) x
    rw [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul, neg_one_mul, neg_one_mul,
      sub_neg_eq_add] at this
    exact this
  have e : delta_symbol_half D δ g (-x) - delta_symbol_half D δ g x =
      ((δ (-x) + δ x - x * δ (-1)) / x + δ (-1)) * derivative_ratio_valuation_dichotomy_main D g / 2 := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    rw [Derivation.map_neg]
    field_simp
    ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_lift_with_decomposition), map_mul, mul_comm (w (derivative_ratio_valuation_dichotomy_main D g))]
  refine mul_le_mul' ?_ le_rfl
  refine (w.map_add _ _).trans (max_le ?_ (delta_neg_one_valuation_bound_valuation_map_and_derivation_transfer h))
  rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 hx)]
  exact hm

theorem scaled_argument_diff_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : approximation_sequence 2 w δ) (exists_lift_with_decomposition : w 2 ≠ 0)
    {r k : F} (hr : r ≠ 0) (hk : k ≠ 0) :
    w (delta_symbol_half D δ (r * k) k - delta_symbol_half D δ r k) ≤ w (derivative_ratio_valuation_dichotomy_main D k) := by
  have hm := one_d_propagation.symbol_product_levinson_bound D h hr hk hk
  rw [one_d_propagation.symbol_vanishing_diagonal, sub_zero] at hm
  have e : delta_symbol_half D δ (r * k) k - delta_symbol_half D δ r k = (symbol D δ (r * k) k - symbol D δ r k) / 2 := by
    unfold delta_symbol_half; ring
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_lift_with_decomposition), mul_comm (w (derivative_ratio_valuation_dichotomy_main D k))]
  exact hm

theorem squared_valuation_bound_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (hq : q_add_mul_structure w δ q) {g k : F}
    (hg : g ≠ 0) (hk : k ≠ 0) :
    w (delta_symbol_half D δ g k) ^ 2 ≤ max (w (submodule_x D δ q g k)) (max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D k)) ^ 2) := by
  have integral_valued_implies_bounded_denominator : ∀ y : F, y ≠ 0 → w (q y / y ^ 2) ≤ 1 := fun y hy => by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hy) 2)]
    exact hq.bound y
  have e : delta_symbol_half D δ g k ^ 2 = submodule_x D δ q g k - (q g / g ^ 2 * derivative_ratio_valuation_dichotomy_main D k ^ 2 +
      q k / k ^ 2 * derivative_ratio_valuation_dichotomy_main D g ^ 2 + derivative_ratio_valuation_dichotomy_main D g * derivative_ratio_valuation_dichotomy_main D k) := by
    unfold submodule_x; ring
  have hM1 : w (derivative_ratio_valuation_dichotomy_main D g) ≤ max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D k)) := le_max_left _ _
  have hM2 : w (derivative_ratio_valuation_dichotomy_main D k) ≤ max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D k)) := le_max_right _ _
  rw [← map_pow, e]
  refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (integral_valued_implies_bounded_denominator g hg) (pow_le_pow_left' hM2 2)).trans_eq (one_mul _)
  · rw [map_mul, map_pow]
    exact (mul_le_mul' (integral_valued_implies_bounded_denominator k hk) (pow_le_pow_left' hM1 2)).trans_eq (one_mul _)
  · rw [map_mul, sq]
    exact mul_le_mul' hM1 hM2

theorem negated_squared_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (h : approximation_sequence 2 w δ)
    (hfr : q_add_mul_structure w δ q) (exists_lift_with_decomposition : w 2 ≠ 0) {r x : F} (hr : r ≠ 0) (hx : x ≠ 0) :
    w (delta_symbol_half D δ r x) ^ 2 ≤ max (w (submodule_x D δ q (r * -x) (-x)))
      (max (w (derivative_ratio_valuation_dichotomy_main D r)) (w (derivative_ratio_valuation_dichotomy_main D x)) ^ 2) := by
  set M := max (w (derivative_ratio_valuation_dichotomy_main D r)) (w (derivative_ratio_valuation_dichotomy_main D x)) with matrix_def_proof
  have hnx : -x ≠ 0 := neg_ne_zero.2 hx
  have hom : derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by unfold derivative_ratio_valuation_dichotomy_main; rw [map_neg, neg_div_neg_eq]
  have hf := squared_valuation_bound_2 D hfr (mul_ne_zero hr hnx) hnx
  have hM : max (w (derivative_ratio_valuation_dichotomy_main D (r * -x))) (w (derivative_ratio_valuation_dichotomy_main D (-x))) ≤ M := by
    rw [one_d_propagation.multiplicative_valuation_injectivity_and_permutation_symmetry D hr hnx, hom]
    exact max_le ((w.map_add _ _).trans le_rfl) (le_max_right _ _)
  have idempotent_commutes_with_a := scaled_argument_diff_valuation_bound D h exists_lift_with_decomposition hr hnx
  rw [hom] at idempotent_commutes_with_a
  have matrix_dim := antisymmetric_diff_valuation_bound D h exists_lift_with_decomposition hr hx
  have e : delta_symbol_half D δ r x = delta_symbol_half D δ (r * -x) (-x) - (delta_symbol_half D δ (r * -x) (-x) - delta_symbol_half D δ r (-x)) -
      (delta_symbol_half D δ r (-x) - delta_symbol_half D δ r x) := by ring
  have h1 : w (delta_symbol_half D δ r x) ≤ max (w (delta_symbol_half D δ (r * -x) (-x))) M := by
    rw [e]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans (max_le (le_max_left _ _) ?_)) ?_)
    · exact le_max_of_le_right (idempotent_commutes_with_a.trans (le_max_right _ _))
    · exact le_max_of_le_right (matrix_dim.trans (le_max_left _ _))
  rcases le_max_iff.1 h1 with h2 | h2
  · exact (pow_le_pow_left' h2 2).trans (hf.trans (max_le_max le_rfl (pow_le_pow_left' hM 2)))
  · exact le_max_of_le_right (pow_le_pow_left' h2 2)

theorem valuation_bound_with_theta {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (h : approximation_sequence 2 w δ) (exists_lift_with_decomposition : w 2 ≠ 0)
    {Θ : Γ} {r x : F} (hr : r ≠ 0) (hx : x ≠ 0) (hg : 1 + r ≠ 0) (hl : derivative_ratio_valuation_dichotomy_main D x ≠ 0)
    (hr1 : w r = 1) (hg1 : w (1 + r) ≤ 1) (hΘ : Θ ≤ w x)
    (h5 : w ((1 + r) * x * delta_symbol_half D δ x ((1 + r) * x) / derivative_ratio_valuation_dichotomy_main D x) ^ 2 = Θ * w x) :
    w (delta_symbol_half D δ r x) ≤ w (derivative_ratio_valuation_dichotomy_main D x) := by
  have h2 : (2 : F) ≠ 0 := fun e => exists_lift_with_decomposition (by rw [e, map_zero])
  have h_log_height_7 : w (derivative_ratio_valuation_dichotomy_main D x) ≠ 0 := (Valuation.ne_zero_iff w).2 hl
  have hxw : w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  set l := w (derivative_ratio_valuation_dichotomy_main D x) with h_l_eq
  set J := w (delta_symbol_half D δ x ((1 + r) * x)) with def_j_eq
  set g := w (1 + r) with g_def_2
  have mv_polynomial_split_var_equiv : (g * J) ^ 2 * w x ^ 2 = Θ * w x * l ^ 2 := by
    rw [← h5, map_div₀, map_mul, map_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h_log_height_7)]
    simp only [mul_pow]
    rw [mul_right_comm]
  have hY : (g * J) ^ 2 * w x ^ 2 ≤ l ^ 2 * w x ^ 2 := by
    rw [mv_polynomial_split_var_equiv, sq (w x), mul_comm (l ^ 2)]
    exact mul_le_mul' (mul_le_mul' hΘ le_rfl) le_rfl
  have hA : g * J ≤ l := by
    have := (mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 hxw) 2)).1 hY
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 this
  have e1 : r * symbol D δ r x =
      (1 + r) * symbol D δ (1 + r) x + (δ r - δ (1 + r)) * derivative_ratio_valuation_dichotomy_main D x := by
    have hD : D (1 + r) = D r := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
    unfold symbol derivative_ratio_valuation_dichotomy_main
    rw [hD]
    field_simp
    ring
  have hd : w (δ r - δ (1 + r)) ≤ w 2 := by
    have ha := h.add 1 r
    rw [Nat.cast_ofNat, map_one, hr1, max_self, mul_one] at ha
    have e : δ r - δ (1 + r) = -(δ (1 + r) - δ 1 - δ r) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rw [Valuation.map_neg]; exact ha) (one_d_propagation.additive_map_one_valuation_bound h)
  have e2 := one_d_propagation.symbol_product_levinson_bound D h hg hx hx
  rw [one_d_propagation.symbol_vanishing_diagonal, sub_zero] at e2
  have ratio_bilinear_derivation_difference : symbol D δ ((1 + r) * x) x = -(2 * delta_symbol_half D δ x ((1 + r) * x)) := by
    rw [one_d_propagation.symbol_antisymmetry D δ ((1 + r) * x) x]
    unfold delta_symbol_half
    rw [mul_div_cancel₀ _ h2]
  have bounded_rational_projection_from_linear_map : r * symbol D δ r x = -((1 + r) * (symbol D δ ((1 + r) * x) x - symbol D δ (1 + r) x))
      + (1 + r) * -(2 * delta_symbol_half D δ x ((1 + r) * x)) + (δ r - δ (1 + r)) * derivative_ratio_valuation_dichotomy_main D x := by
    rw [e1, ← ratio_bilinear_derivation_difference]; ring
  have hS : w (symbol D δ r x) ≤ w 2 * l := by
    have bounded_height_and_index_main_implication : w (r * symbol D δ r x) = w (symbol D δ r x) := by rw [map_mul, hr1, one_mul]
    rw [← bounded_height_and_index_main_implication, bounded_rational_projection_from_linear_map]
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) ?_)
    · rw [Valuation.map_neg, map_mul]
      exact (mul_le_mul' hg1 e2).trans_eq (one_mul _)
    · rw [map_mul, Valuation.map_neg, map_mul]
      calc g * (w 2 * J) = w 2 * (g * J) := by rw [mul_left_comm]
        _ ≤ w 2 * l := mul_le_mul' le_rfl hA
    · rw [map_mul]
      exact mul_le_mul' hd le_rfl
  unfold delta_symbol_half
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 exists_lift_with_decomposition), mul_comm]
  exact hS

theorem algebraic_exponent_inequality {a J l t H two : Γ} (hl : l ≠ 0)
    (left_kernel_of_one_minus_eps : (J * l) ^ 2 ≤ max H ((l * max 1 t) ^ 2))
    (hH : a ^ 2 * H ^ 7 ≤ two ^ 7 * l ^ 14) (hT : a ^ 2 * t ^ 14 ≤ two ^ 7) :
    a ^ 2 * J ^ 14 ≤ max (two ^ 7) (a ^ 2) := by
  have h_last_bound : 0 < l ^ 14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rcases le_max_iff.1 left_kernel_of_one_minus_eps with h | h
  · refine le_max_of_le_left ?_
    rw [← mul_le_mul_iff_left₀ h_last_bound]
    calc a ^ 2 * J ^ 14 * l ^ 14 = a ^ 2 * ((J * l) ^ 2) ^ 7 := by
          rw [← pow_mul, mul_pow, mul_assoc]
      _ ≤ a ^ 2 * H ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ ≤ two ^ 7 * l ^ 14 := hH
  · have param_ineq_result : J ≤ max 1 t := by
      have h' := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 h
      rw [mul_comm l] at h'
      exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 hl)).1 h'
    rcases le_max_iff.1 param_ineq_result with h1 | h1
    · exact le_max_of_le_right ((mul_le_mul' le_rfl (pow_le_one' h1 14)).trans_eq (mul_one _))
    · exact le_max_of_le_left ((mul_le_mul' le_rfl (pow_le_pow_left' h1 14)).trans hT)

theorem valuation_product_ratio_identity_valuation_map_and_derivation_transfer_2 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) (descent_data_structure_valuation_derivation_core_3 : F) (h23 : w (b 2) = w (b 3)) :
    w ((b 2 * b 0 * b 1 * b 3) ^ 2 * (descent_data_structure_valuation_derivation_core_3 / b 2) ^ 7 / b 2) =
      w (b 0 / b 1) ^ 2 * w (b 1 / b 3) ^ 4 * w descent_data_structure_valuation_derivation_core_3 ^ 7 := by
  have e : (b 2 * b 0 * b 1 * b 3) ^ 2 * (descent_data_structure_valuation_derivation_core_3 / b 2) ^ 7 / b 2 =
      (b 0 / b 1) ^ 2 * (b 1 / b 3) ^ 4 * (b 3 / b 2) ^ 6 * descent_data_structure_valuation_derivation_core_3 ^ 7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
  have e1 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, e1, one_pow, mul_one]

theorem sorted_list_elements_are_permutations {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)], ∃ τ : Perm (Fin 4), b = u ∘ τ := by
  intro b hb
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), sorted_index_map w u = u ∘ τ :=
    ⟨(if w (u 1) < w (u 0) then swap 0 1 else 1) * (if w (u 3) < w (u 2) then swap 2 3 else 1),
      by unfold sorted_index_map; rw [Perm.coe_mul]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨τ, hτ⟩
  · refine ⟨τ * (swap 0 2 * swap 1 3), ?_⟩
    rw [one_d_propagation.swap_function_explicit, hτ, Perm.coe_mul, Perm.coe_mul]
    funext i
    fin_cases i <;> rfl

theorem sorted_first_two_valuation_order {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∀ b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)], w (b 0) ≤ w (b 1) := by
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · unfold sorted_index_map
    split_ifs with h1 h2
    · exact h1.le
    · exact h1.le
    · exact not_lt.1 h1
    · exact not_lt.1 h1
  · show w (sorted_index_map w u 2) ≤ w (sorted_index_map w u 3)
    unfold sorted_index_map
    split_ifs <;> first | exact le_of_lt (by assumption) | exact not_lt.1 (by assumption)

theorem lam_D_invariant_on_sorted_list {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (L : Γ)
    (hL : w (lam D (sorted_index_map w u)) = L) : ∀ b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)], w (lam D b) = L := by
  intro b hb
  obtain ⟨τ, hτ⟩ := sorted_list_elements_are_permutations w u (sorted_index_map w u) (by simp)
  have hs : ∀ i, sorted_index_map w u i ≠ 0 := fun i => by rw [hτ]; exact hu _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact hL
  · rw [← hL]
    show w (derivative_ratio_valuation_dichotomy_main D (sorted_index_map w u 3 / sorted_index_map w u 1)) = w (derivative_ratio_valuation_dichotomy_main D (sorted_index_map w u 1 / sorted_index_map w u 3))
    rw [← inv_div, one_d_propagation.derivation_inverse_negation_valuation_injectivity_and_permutation_symmetry D (div_ne_zero (hs 1) (hs 3)),
      Valuation.map_neg]

theorem symmetric_in_arguments_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : submodule_x D δ q g h = submodule_x D δ q h g := by
  unfold submodule_x delta_symbol_half symbol
  ring

theorem valuation_product_ratio_identity_valuation_map_and_derivation_transfer_3 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ i, b i ≠ 0) (E : F) (h23 : w (b 2) = w (b 3)) :
    w ((b 0 * b 1 * b 2 * b 3) ^ 2 * (E / b 2) ^ 7 / b 0) =
      w (b 0 / b 1) * w (b 1 / b 3) ^ 3 * w E ^ 7 := by
  have e : (b 0 * b 1 * b 2 * b 3) ^ 2 * (E / b 2) ^ 7 / b 0 =
      b 0 / b 1 * (b 1 / b 3) ^ 3 * (b 3 / b 2) ^ 5 * E ^ 7 := by
    field_simp [hb 0, hb 1, hb 2, hb 3]
    try ring
  have e1 : w (b 3 / b 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 (hb 3))]
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, e1, one_pow, mul_one]

theorem valuation_power_inequality_valuation_map_and_derivation_transfer {a t L H E Θ two : Γ} (ha : a ≤ 1) (hΘ : Θ ≤ 1) (h_cast_nonneg_3 : Θ ≠ 0)
    (hl : L ≠ 0) (hH : a ^ 2 * H ^ 7 ≤ two ^ 7 * L ^ 14)
    (hn : (a * Θ ^ 3 * E ^ 7) ^ 7 ≤ two ^ 49 * (Θ ^ 28 * L ^ 98))
    (hs : t * L ^ 2 ≤ max E (a * Θ * H)) : a * t ^ 7 ≤ two ^ 7 := by
  have hn1 : a * Θ ^ 3 * E ^ 7 ≤ two ^ 7 * Θ ^ 4 * L ^ 14 := by
    rw [show two ^ 49 * (Θ ^ 28 * L ^ 98) = (two ^ 7 * Θ ^ 4 * L ^ 14) ^ 7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hE : a * E ^ 7 ≤ two ^ 7 * L ^ 14 := by
    have h3 : (0 : Γ) < Θ ^ 3 := zero_lt_iff.2 (pow_ne_zero 3 h_cast_nonneg_3)
    rw [← mul_le_mul_iff_left₀ h3]
    calc a * E ^ 7 * Θ ^ 3 = a * Θ ^ 3 * E ^ 7 := mul_right_comm _ _ _
      _ ≤ two ^ 7 * Θ ^ 4 * L ^ 14 := hn1
      _ = two ^ 7 * L ^ 14 * Θ ^ 3 * Θ := by rw [pow_succ Θ 3]; ac_rfl
      _ ≤ two ^ 7 * L ^ 14 * Θ ^ 3 := mul_le_of_le_one_right' hΘ
  have h_last_bound : 0 < L ^ 14 := zero_lt_iff.2 (pow_ne_zero _ hl)
  rw [← mul_le_mul_iff_left₀ h_last_bound]
  have e : a * t ^ 7 * L ^ 14 = a * (t * L ^ 2) ^ 7 := by
    rw [mul_pow, ← pow_mul, mul_assoc]
  rw [e]
  rcases le_max_iff.1 hs with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' h 7)).trans hE
  · calc a * (t * L ^ 2) ^ 7 ≤ a * (a * Θ * H) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left' h 7)
      _ = a * a ^ 7 * Θ ^ 7 * H ^ 7 := by rw [mul_pow, mul_pow]; ac_rfl
      _ = a ^ 6 * a ^ 2 * Θ ^ 7 * H ^ 7 := by rw [← pow_succ', ← pow_add]
      _ = (a ^ 6 * Θ ^ 7) * (a ^ 2 * H ^ 7) := by ac_rfl
      _ ≤ 1 * (two ^ 7 * L ^ 14) :=
        mul_le_mul' (mul_le_one' (pow_le_one' ha 6) (pow_le_one' hΘ 7)) hH
      _ = two ^ 7 * L ^ 14 := one_mul _

theorem strict_inequality_product_lt {A B C : Γ} (hB : B ≤ 1) (hC : C < 1) (hA : A ≠ 0) :
    C * (A * B) < A := by
  calc C * (A * B) ≤ C * A := mul_le_mul' le_rfl (mul_le_of_le_one_right' hB)
    _ < 1 * A := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 hA)).2 hC
    _ = A := one_mul A

theorem derivation_valuation_bound_valuation_map_and_derivation_transfer_3 (hG : bounded_by_power_set) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) {w : Valuation F Γ}
    {δ q : F → F} {L Θ : Γ} (h : one_condition_def D w δ q u L Θ) {b : Fin 4 → F}
    (hb : b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)]) (h3 : w (b 3) = norm_sup w b)
    (hc : ¬ w (b 0 + b 1) < w (b 1)) :
    w ((b 0 / b 1) ^ 2 * delta_ratio_over_lam D δ b ^ 14) ≤ max (w 2 ^ 7) (w (b 0 / b 1) ^ 2) := by
  have h_pow_le_3 := (valuation_bound_and_identity hG K F D u hu w δ q L Θ h).2 b hb h3
  obtain ⟨h21, hap, hfr, -, norm_sq_eq_x, -, hL, l_pos, -, h_matrix_eq, h_cast_nonneg_3, -, h_defect_lower_bound⟩ := id h
  have h_9 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have exists_lift_with_decomposition : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_9
  obtain ⟨τ, hτ⟩ := sorted_list_elements_are_permutations w u b hb
  have b_ne_zero_x : ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have map_prod_eq_finprod := sorted_first_two_valuation_order w u b hb
  have is_homogeneous := lam_D_invariant_on_sorted_list D w u hu.ne L hL b hb
  have h_log_height_7 : w (derivative_ratio_valuation_dichotomy_main D (b 1 / b 3)) = L := is_homogeneous
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero (b_ne_zero_x 1) (b_ne_zero_x 3)
  have hr : b 0 / b 1 ≠ 0 := div_ne_zero (b_ne_zero_x 0) (b_ne_zero_x 1)
  rw [if_neg hc] at h_pow_le_3
  have hμ := h_pow_le_3.2
  have h_w_ne_zero_3 : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (b_ne_zero_x 3)
  have w_b1_lt_w_b3 : w (b 1) < w (b 3) := by
    have : w (b 1 / b 3) < 1 := hμ ▸ h_defect_lower_bound
    rwa [map_div₀, div_lt_one₀ (zero_lt_iff.2 h_w_ne_zero_3)] at this
  have height_zero_one_bound : w (b 0 + b 1) = w (b 1) :=
    le_antisymm ((w.map_add _ _).trans (max_le map_prod_eq_finprod le_rfl)) (not_lt.1 hc)
  have h23 : w (b 2) = w (b 3) := by
    apply one_d_propagation.valuation_sum_dominance_valuation_injectivity_and_permutation_symmetry w (a := b 3) (b := b 2)
    rw [show b 3 + b 2 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg, height_zero_one_bound]
    exact w_b1_lt_w_b3
  have aeval_scaling_result : w (b 0) < w (b 2) := h23 ▸ lt_of_le_of_lt map_prod_eq_finprod w_b1_lt_w_b3
  have growth_bound_result : w (b 1) < w (b 2) := h23 ▸ w_b1_lt_w_b3
  set c : Perm (Fin 4) := swap 0 1 * swap 0 2 with h_c_def_4
  set v := b ∘ ⇑c with v_def_x
  have cons_le_sum_pairs : v 0 = b 2 := rfl
  have hv1 : v 1 = b 0 := rfl
  have global_presentation_existence_conjecture_trivial : v 2 = b 1 := rfl
  have h_projection : v 3 = b 3 := rfl
  have hσ : u ∘ ⇑(τ * c) = v := by rw [Perm.coe_mul, v_def_x, hτ]; rfl
  have box_extension_bound : ∀ i, ¬ witt_congruence_pair D w (good_tuple_drop i v) := by
    intro i hN
    obtain ⟨-, h1, h2⟩ := hN
    fin_cases i
    · change w (b 2 + b 0) < w (b 0) at h1
      rw [w.map_add_eq_of_lt_left aeval_scaling_result] at h1
      exact absurd (h1.trans aeval_scaling_result) (lt_irrefl _)
    · change w (b 2 + b 1) < w (b 1) at h1
      rw [w.map_add_eq_of_lt_left growth_bound_result] at h1
      exact absurd (h1.trans growth_bound_result) (lt_irrefl _)
    · change w (b 2 + b 3) < w (b 0) at h2
      rw [show b 2 + b 3 = -(b 0 + b 1) by linear_combination hsum, Valuation.map_neg, height_zero_one_bound]
        at h2
      exact absurd (lt_of_le_of_lt map_prod_eq_finprod h2) (lt_irrefl _)
  have term_kkkmqk : w (v 0) = norm_sup w v := by
    rw [cons_le_sum_pairs, v_def_x, one_d_propagation.valuation_symmetric_function_surjective w b c c.surjective, ← h3, h23]
  have hIs : solution_form D w δ q v (specific_cross_term D δ q v / v 0) := Or.inr ⟨box_extension_bound, Or.inl ⟨term_kkkmqk, rfl⟩⟩
  have hn := norm_sq_eq_x (τ * c) (specific_cross_term D δ q v / v 0) (by rw [hσ]; exact hIs)
  rw [hσ, h_matrix_eq] at hn
  unfold valuation_lt_r specific_cross_term at hn
  rw [Fin.prod_univ_four, cons_le_sum_pairs, hv1, global_presentation_existence_conjecture_trivial, h_projection, valuation_product_ratio_identity_valuation_map_and_derivation_transfer_2 w b b_ne_zero_x _ h23, hμ] at hn
  set H := w (submodule_x D δ q (-b 0 / b 3) (-b 1 / b 3)) with h_height_def
  have hn' : w (b 0 / b 1) ^ 2 * Θ ^ 4 * H ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 14 := by
    rw [show w 2 ^ 49 * (Θ ^ 28 * L ^ 98) = (w 2 ^ 7 * Θ ^ 4 * L ^ 14) ^ 7 by
      simp only [mul_pow, ← pow_mul]; rw [mul_assoc]] at hn
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 hn
  have hH : w (b 0 / b 1) ^ 2 * H ^ 7 ≤ w 2 ^ 7 * L ^ 14 := by
    rw [mul_right_comm _ (Θ ^ 4), mul_right_comm (w 2 ^ 7)] at hn'
    exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 (pow_ne_zero 4 h_cast_nonneg_3))).1 hn'
  have hj := negated_squared_bound D hap hfr exists_lift_with_decomposition hr hx
  have idempotent_commutes_with_a : b 0 / b 1 * -(b 1 / b 3) = -b 0 / b 3 := by field_simp [b_ne_zero_x 1]
  rw [idempotent_commutes_with_a, ← neg_div] at hj
  have hα : w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) = w (ratio_over_lam D b) * L := by
    unfold ratio_over_lam; rw [map_div₀, is_homogeneous, div_mul_cancel₀ _ l_pos]
  have hM : max (w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1))) (w (derivative_ratio_valuation_dichotomy_main D (b 1 / b 3))) ≤ L * max 1 (w (ratio_over_lam D b)) := by
    have hl' : w (derivative_ratio_valuation_dichotomy_main D (b 1 / b 3)) = L := is_homogeneous
    rw [hα, hl', mul_comm (w (ratio_over_lam D b))]
    exact max_le ((mul_le_mul' le_rfl (le_max_right _ _)))
      ((mul_le_mul' le_rfl (le_max_left _ _)).trans_eq' (mul_one _))
  have left_kernel_of_one_minus_eps : (w (delta_ratio_over_lam D δ b) * L) ^ 2 ≤ max H ((L * max 1 (w (ratio_over_lam D b))) ^ 2) := by
    have e : w (delta_ratio_over_lam D δ b) * L = w (delta_symbol_half D δ (b 0 / b 1) (b 1 / b 3)) := by
      unfold delta_ratio_over_lam; rw [map_div₀, is_homogeneous, div_mul_cancel₀ _ l_pos]
    rw [e]
    exact hj.trans (max_le_max le_rfl (pow_le_pow_left' hM 2))
  have imaginary_part_inequality : w (b 0 / b 1) ≤ 1 := by
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 (b_ne_zero_x 1))]; exact map_prod_eq_finprod
  rw [map_mul, map_pow, map_pow]
  by_cases height_eq_one_when_in_ring : 1 < w (ratio_over_lam D b)
  swap
  ·
    have e : max 1 (w (ratio_over_lam D b)) = max (1 : Γ) 0 := by
      rw [max_eq_left (not_lt.1 height_eq_one_when_in_ring), max_eq_left zero_le']
    rw [e] at left_kernel_of_one_minus_eps
    have valuation_subring_integral_2 : w (b 0 / b 1) ^ 2 * (0 : Γ) ^ 14 ≤ w 2 ^ 7 := by
      rw [zero_pow (by norm_num), mul_zero]; exact zero_le'
    exact algebraic_exponent_inequality l_pos left_kernel_of_one_minus_eps hH valuation_subring_integral_2
  have h_exp_growth : L < w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) := by
    rw [hα]
    calc L = 1 * L := (one_mul L).symm
      _ < w (ratio_over_lam D b) * L := (mul_lt_mul_iff_left₀ (zero_lt_iff.2 l_pos)).2 height_eq_one_when_in_ring
  have alpha_ne_zero : w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' h_exp_growth)
  have hs : b 2 / b 3 = -1 - b 1 / b 3 - b 0 / b 1 * (b 1 / b 3) := by
    field_simp [b_ne_zero_x 1, b_ne_zero_x 3]
    first
      | linear_combination hsum
      | linear_combination -hsum
      | linear_combination b 3 * hsum
      | linear_combination -(b 3 * hsum)
  have rep_zero_witness : D (b 1 / b 3) = derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) * (b 1 / b 3) := by
    unfold derivative_ratio_valuation_dichotomy_main; rw [div_mul_cancel₀ _ hx]
  have norm_quotient_ge_one : D (b 0 / b 1) = derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) * (b 0 / b 1) := by
    unfold derivative_ratio_valuation_dichotomy_main; rw [div_mul_cancel₀ _ hr]
  have scaled_product_param : D (b 2 / b 3) = -(derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) * (b 1 / b 3)) -
      (b 0 / b 1 * (derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) * (b 1 / b 3)) +
        b 1 / b 3 * (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1) * (b 0 / b 1))) := by
    rw [hs, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz, rep_zero_witness, norm_quotient_ge_one]
    simp only [smul_eq_mul]
    ring
  have ratio_maps_to_one : w (b 2 / b 3) = 1 := by rw [map_div₀, h23, div_self h_w_ne_zero_3]
  have h_x_le_theta : w (b 1 / b 3) = Θ := hμ
  have h_remaining_13 : Θ ≤ 1 := h_defect_lower_bound.le
  have hβ : w (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3)) < w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) := by
    have hxl : w (derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) * (b 1 / b 3)) < w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) := by
      rw [map_mul, h_log_height_7, h_x_le_theta]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h_remaining_13) h_exp_growth
    have eβ : w (derivative_ratio_valuation_dichotomy_main D (b 2 / b 3)) = w (D (b 2 / b 3)) := by
      unfold derivative_ratio_valuation_dichotomy_main; rw [map_div₀, ratio_maps_to_one, div_one]
    rw [eβ, scaled_product_param]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact hxl
    · refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' imaginary_part_inequality) hxl
      · rw [map_mul, map_mul, h_x_le_theta]
        exact strict_inequality_product_lt imaginary_part_inequality h_defect_lower_bound alpha_ne_zero
  have h_length_bound_2 : w (weight_function_sum_of_ratios D b) = w (derivative_ratio_valuation_dichotomy_main D (b 0 / b 1)) := by
    unfold weight_function_sum_of_ratios; exact w.map_add_eq_of_lt_left hβ
  have h_exists_index : ∀ i, ¬ witt_congruence_pair D w (good_tuple_drop i b) := by
    intro i hN
    obtain ⟨-, h1, -⟩ := hN
    fin_cases i
    · change w (b 0 + b 1) < w (b 1) at h1
      exact hc h1
    · change w (b 0 + b 2) < w (b 2) at h1
      rw [w.map_add_eq_of_lt_right aeval_scaling_result] at h1
      exact lt_irrefl _ h1
    · change w (b 0 + b 3) < w (b 3) at h1
      rw [w.map_add_eq_of_lt_right (h23 ▸ aeval_scaling_result)] at h1
      exact lt_irrefl _ h1
  set X := specific_cross_term D δ q (b ∘ swap 0 2) with h_ratio_quantity_eq
  have h_span_bound : w X = H := by
    rw [h_ratio_quantity_eq, h_height_def]
    unfold specific_cross_term
    rw [symmetric_in_arguments_valuation_map_and_derivation_transfer]
    rfl
  set E' := b 0 * X / b 2 + derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) * weight_function_sum_of_ratios D b with term_qbdnkt
  have trace_adjoin_simple : solution_form D w δ q b (b 0 * X / b 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) * weight_function_sum_of_ratios D b / b 2) :=
    Or.inr ⟨h_exists_index, Or.inr ⟨h3 ▸ lt_of_le_of_lt map_prod_eq_finprod w_b1_lt_w_b3, h23.trans h3, h3, rfl⟩⟩
  have hn2 := norm_sq_eq_x τ _ (by rw [← hτ]; exact trace_adjoin_simple)
  rw [← hτ, h_matrix_eq] at hn2
  have exponential_bound_k_bounded_field_degree_framework : b 0 * X / b 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) * weight_function_sum_of_ratios D b / b 2 = E' / b 2 := by
    rw [term_qbdnkt]; field_simp [b_ne_zero_x 2]; try ring
  unfold valuation_lt_r at hn2
  rw [exponential_bound_k_bounded_field_degree_framework, Fin.prod_univ_four, valuation_product_ratio_identity_valuation_map_and_derivation_transfer_3 w b b_ne_zero_x _ h23, h_x_le_theta] at hn2
  have hsplit : w (ratio_over_lam D b) * L ^ 2 ≤ max (w E') (w (b 0 / b 1) * Θ * H) := by
    have e1 : derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) * weight_function_sum_of_ratios D b = E' - b 0 * X / b 2 := by rw [term_qbdnkt]; ring
    have e2 : w (derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) * weight_function_sum_of_ratios D b) = w (ratio_over_lam D b) * L ^ 2 := by
      rw [map_mul, h_length_bound_2, hα, h_log_height_7, sq]; ac_rfl
    have ratio_bilinear_derivation_difference : w (b 0 * X / b 2) = w (b 0 / b 1) * Θ * H := by
      have e : b 0 * X / b 2 = b 0 / b 1 * (b 1 / b 3) * (b 3 / b 2) * X := by
        field_simp [b_ne_zero_x 1, b_ne_zero_x 2, b_ne_zero_x 3]
        try ring
      have bounded_rational_projection_from_linear_map : w (b 3 / b 2) = 1 := by
        rw [map_div₀, h23, div_self h_w_ne_zero_3]
      rw [e, map_mul, map_mul, map_mul, bounded_rational_projection_from_linear_map, mul_one, h_x_le_theta, h_span_bound]
    rw [← e2, e1, ← ratio_bilinear_derivation_difference]
    exact w.map_sub _ _
  have aw_sq_bound := valuation_power_inequality_valuation_map_and_derivation_transfer imaginary_part_inequality h_remaining_13 h_cast_nonneg_3 l_pos hH hn2 hsplit
  have hT : w (b 0 / b 1) ^ 2 * w (ratio_over_lam D b) ^ 14 ≤ w 2 ^ 7 := by
    have h_pow_le_one_2 : w 2 ^ 7 ≤ 1 := pow_le_one' h21.le 7
    calc w (b 0 / b 1) ^ 2 * w (ratio_over_lam D b) ^ 14 = (w (b 0 / b 1) * w (ratio_over_lam D b) ^ 7) ^ 2 := by
          rw [mul_pow, ← pow_mul]
      _ ≤ (w 2 ^ 7) ^ 2 := pow_le_pow_left' aw_sq_bound 2
      _ = w 2 ^ 7 * w 2 ^ 7 := sq _
      _ ≤ w 2 ^ 7 * 1 := mul_le_mul' le_rfl h_pow_le_one_2
      _ = w 2 ^ 7 := mul_one _
  exact algebraic_exponent_inequality l_pos left_kernel_of_one_minus_eps hH hT

theorem derivation_valuation_bound_curried : bounded_by_power_set → type_c fun {_ F} _ _ _ D u => ∀ (w : Valuation F Γ) (δ q : F → F)
    (L Θ : Γ), one_condition_def D w δ q u L Θ → ∀ b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)], w (b 3) = norm_sup w b →
      w ((b 0 / b 1) ^ 2 * delta_ratio_over_lam D δ b ^ 14) ≤ max (w 2 ^ 7) (w (b 0 / b 1) ^ 2) := by
  intro hG K F _ _ _ _ _ D u hu w δ q L Θ h b hb h3
  have h_pow_le_3 := (valuation_bound_and_identity hG K F D u hu w δ q L Θ h).2 b hb h3
  have hP := sorted_valuation_ratio_bound hG K F D u hu w δ q L Θ h b hb h3
  obtain ⟨h21, hap, hfr, -, norm_sq_eq_x, -, hL, l_pos, -, h_matrix_eq, h_cast_nonneg_3, -, mf_height_exponent_bound⟩ := id h
  have h_9 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have exists_lift_with_decomposition : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_9
  obtain ⟨τ, hτ⟩ := sorted_list_elements_are_permutations w u b hb
  have b_ne_zero_x : ∀ i, b i ≠ 0 := fun i => by rw [hτ]; exact hu.ne _
  have hsum : b 0 + b 1 + b 2 + b 3 = 0 := by
    have := hu.eq
    rw [← Equiv.sum_comp τ, Fin.sum_univ_four] at this
    rw [hτ]; exact this
  have hoff : b 0 + b 1 ≠ 0 := by
    rw [hτ]; exact hu.off _ _ (fun e => absurd (τ.injective e) (by decide))
  have map_prod_eq_finprod := sorted_first_two_valuation_order w u b hb
  have hb1 := b_ne_zero_x 1
  have h_growth_bound_5 := b_ne_zero_x 3
  have is_homogeneous := lam_D_invariant_on_sorted_list D w u hu.ne L hL b hb
  have hl : derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) ≠ 0 := fun e => l_pos (by rw [← is_homogeneous]; unfold lam; rw [e, map_zero])
  have hx : b 1 / b 3 ≠ 0 := div_ne_zero (b_ne_zero_x 1) (b_ne_zero_x 3)
  have hr : b 0 / b 1 ≠ 0 := div_ne_zero (b_ne_zero_x 0) (b_ne_zero_x 1)
  by_cases hc : w (b 0 + b 1) < w (b 1)
  ·
    rw [if_pos hc] at h_pow_le_3
    refine one_d_propagation.valuation_power_from_unit_bound b ?_
    have hg : 1 + b 0 / b 1 ≠ 0 := by
      rw [show 1 + b 0 / b 1 = (b 0 + b 1) / b 1 by rw [add_div, div_self (b_ne_zero_x 1), add_comm]]
      exact div_ne_zero hoff (b_ne_zero_x 1)
    have bounded_height_and_index_main_implication : b 1 * sum_ratio_term D δ b / lam D b = (1 + b 0 / b 1) * (b 1 / b 3) *
        delta_symbol_half D δ (b 1 / b 3) ((1 + b 0 / b 1) * (b 1 / b 3)) / derivative_ratio_valuation_dichotomy_main D (b 1 / b 3) := by
      rw [show (1 + b 0 / b 1) * (b 1 / b 3) = (b 0 + b 1) / b 3 by field_simp; try ring]
      unfold sum_ratio_term lam
      field_simp
      try ring
    have hr1 : w (b 0 / b 1) = 1 := by
      rw [map_div₀, one_d_propagation.valuation_sum_dominance_valuation_injectivity_and_permutation_symmetry w (a := b 1) (b := b 0)
        (by rw [add_comm]; exact hc), div_self ((Valuation.ne_zero_iff w).2 (b_ne_zero_x 1))]
    have hg1 : w (1 + b 0 / b 1) ≤ 1 := by
      rw [show 1 + b 0 / b 1 = (b 0 + b 1) / b 1 by
          rw [add_div, div_self (b_ne_zero_x 1), add_comm], map_div₀,
        div_le_one₀ ((Valuation.pos_iff w).2 (b_ne_zero_x 1))]
      exact hc.le
    have hj := valuation_bound_with_theta D hap exists_lift_with_decomposition hr hx hg hl hr1 hg1 h_pow_le_3.1 (bounded_height_and_index_main_implication ▸ h_pow_le_3.2)
    unfold delta_ratio_over_lam lam
    rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).2 hl)]
    exact hj
  ·
    exact derivation_valuation_bound_valuation_map_and_derivation_transfer_3 hG hu h hb h3 hc

theorem one_derivation_valuation_result (hG : bounded_by_power_set) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u) {w : Valuation F Γ}
    {δ q : F → F} {L Θ : Γ} (h : one_condition_def D w δ q u L Θ) : One D w δ u L Θ := by
  obtain ⟨hs, h_pow_le_3⟩ := valuation_bound_and_identity hG K F D u hu w δ q L Θ h
  have h2 := valuation_seventh_power_consequence hG K F D u hu w δ q L Θ h
  have h3 := sorted_valuation_ratio_bound hG K F D u hu w δ q L Θ h
  have h4 := derivation_valuation_bound_curried hG K F D u hu w δ q L Θ h
  have cubic_diophantine_bound_for_helper_fn : ∀ b ∈ [sorted_index_map w u, swap_last_two (sorted_index_map w u)], single_map_equivalence_data D w δ b Θ := fun b hb b_norm_bound =>
    ⟨(h_pow_le_3 b hb b_norm_bound).1, h2 b hb b_norm_bound, h3 b hb b_norm_bound, h4 b hb b_norm_bound, (h_pow_le_3 b hb b_norm_bound).2⟩
  exact ⟨h.2.2.2.2.2.2.1, hs, cubic_diophantine_bound_for_helper_fn _ (by simp), cubic_diophantine_bound_for_helper_fn _ (by simp)⟩

theorem existence_of_common_valuation_value (hG : bounded_by_power_set) (hQ : valuation_bound_property_valuation_dichotomy_main) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    (h_extra_12 : valuation_divisibility_property_valuation_dichotomy_main K u (fun _ e => e = 0 ∨ 7 ≤ e)) {B : Set F} (hB : bounded_height_framework.valuation_dichotomy_main.le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u)
    (hz : ∀ y, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S y).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S y).base_valuation u ∧
      ∀ d, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S y).w d) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S y).w d) u) :
    ∃ L, L ≠ 0 ∧ valuation_int_part L = 0 ∧ ∀ y, (C.S y).base_valuation (lam D (sorted_index_map (C.S y).base_valuation u)) = L ∧
      ∀ d, (C.S y).w d (lam D (sorted_index_map ((C.S y).w d) u)) = L := by
  have hI := edge_lam_valuation_existence hG hQ K F D u hu h_extra_12 B hB C hz
  have left_kernel_of_one_minus_eps := leaf_valuation_nonneg hG hQ K F D u hu h_extra_12 B hB C hz
  have kernel_nonzero_3 : ∀ y, lam D (sorted_index_map (C.S y).base_valuation u) ≠ 0 := by
    intro y h0
    obtain ⟨q0, zero_character_bounded_denominator⟩ := (one_d_propagation.derivation_valuation_power_bound_valuation_injectivity_and_permutation_symmetry hG hQ K F D u hu h_extra_12 B hB C y).1
    have ideal_restriction_norm_bound := ((one_d_propagation.derivation_valuation_power_bound_valuation_injectivity_and_permutation_symmetry hG hQ K F D u hu h_extra_12 B hB C y).2 q0 zero_character_bounded_denominator).1
    have aeval_homogeneous_scaling_span_integrality_transcendence : (C.S y).base_valuation 2 < 1 := by simpa using (C.S y).small
    have hH := main_valuation_bound_theorem_valuation_map_and_derivation_transfer hG K F D u hu (C.S y).base_valuation (C.S y).δ0 q0 aeval_homogeneous_scaling_span_integrality_transcendence (C.S y).alpha_idempotent_on_projection zero_character_bounded_denominator ideal_restriction_norm_bound (hz y).1
    exact hH.1 (by rw [h0, map_zero])
  have hK := constant_height_all_nodes C (fun y => lam D (sorted_index_map (C.S y).base_valuation u)) kernel_nonzero_3
    (fun y d hd => left_kernel_of_one_minus_eps y d hd) (fun y d y' d' he => hI.2 y d y' d' he)
  refine ⟨(C.S C.root).base_valuation (lam D (sorted_index_map (C.S C.root).base_valuation u)),
    (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 C.root), (C.S C.root).valuation_int_zero _, fun y => ?_⟩
  have hc : (C.S y).base_valuation (lam D (sorted_index_map (C.S y).base_valuation u)) =
      (C.S C.root).base_valuation (lam D (sorted_index_map (C.S C.root).base_valuation u)) :=
    valuation_injective_on_gamma _ _ ((Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 y))
      ((Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 C.root)) (hK y).1
      (((C.S y).valuation_int_zero _).trans ((C.S C.root).valuation_int_zero _).symm)
  refine ⟨hc, fun d => ?_⟩
  rw [← hI.1 y d, ← hc]
  exact valuation_injective_on_gamma _ _ ((Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 y))
    ((Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 y)) ((C.S y).size d _)
    (((hK y).2 d).trans ((C.S y).valuation_int_zero _).symm)

theorem ordering_hypothesis_propagation : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    ∀ x, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u → ∀ y,
      bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S y).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S y).base_valuation u ∧
      ∀ d, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S y).w d) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S y).w d) u := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C x hx y
  have reduce_polynomial_identity_to_S : ∀ a b, (∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) →
      (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S a).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S a).base_valuation u ∧
        ∀ e, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S a).w e) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S a).w e) u) →
      (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S b).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S b).base_valuation u ∧
        ∀ e, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S b).w e) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S b).w e) u) := by
    rintro a b ⟨e, e', hE⟩ ha
    exact proximity_holds_for_all_directions hG hQ sub_equiv_inductive_4 h_extra_12 hB C b e' (proximity_propagates_along_edge sub_equiv_inductive_4.ne C hE (ha.2 e))
  have h_smul_in_poly : ∀ a b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) a b →
      (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S a).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S a).base_valuation u ∧
        ∀ e, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S a).w e) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S a).w e) u) →
      (bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S b).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S b).base_valuation u ∧
        ∀ e, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S b).w e) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S b).w e) u) := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hbc ih => exact reduce_polynomial_identity_to_S _ _ hbc ih
  have h_rk_apply : ∀ b, Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) C.root b →
      Relation.ReflTransGen (fun a b => ∃ e e', C.Edge ⟨a, e⟩ ⟨b, e'⟩) b C.root := by
    intro b hb
    induction hb with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, e', hE⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e', e, C.symm _ _ hE⟩ ih
  have hPx : bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S x).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S x).base_valuation u ∧
      ∀ e, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S x).w e) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S x).w e) u := by
    refine ⟨hx, fun e => ?_⟩
    have := proximity_order_preserved_under_direction (C.S x) e sub_equiv_inductive_4.ne 1 (by simpa using hx)
    simpa using this
  have h_t_3 := h_smul_in_poly x C.root (h_rk_apply x (C.conn x)) hPx
  exact h_smul_in_poly C.root y (C.conn y) h_t_3

theorem existence_of_smaller_valuation_element : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S y).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S y).base_valuation u ∧
      ∀ d, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S y).w d) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → valuation_int_part L = 0 → (∀ y, (C.S y).base_valuation (lam D (sorted_index_map (C.S y).base_valuation u)) = L ∧
      ∀ d, (C.S y).w d (lam D (sorted_index_map ((C.S y).w d) u)) = L) →
    ∃ X, X ≠ 0 ∧ valuation_int_part X = 0 ∧ X < L ^ 98 ∧ ∀ y, bounded_height_framework.valuation_dichotomy_main.total_rank_sum D (C.S y).base_valuation (C.S y).δ0 u = X := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C hz L hL h_covering_condition h_fderiv_dot
  have hQ' := hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C
  obtain ⟨X, maps_to_approx⟩ := hQ'.1.1
  obtain ⟨t, hBt, -⟩ := C.set_deriv_val_cond C.root
  obtain ⟨d⟩ := one_d_propagation.derivation_direction_nonempty_from_special_element (C.S C.root) hBt.1
  have hBA := one_d_propagation.derivation_valuation_nonzero_bound hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C C.root d
  have hX : X ≠ 0 := by rw [← maps_to_approx C.root]; exact hBA.2
  have h_log_height_nonneg_3 : valuation_int_part X = 0 := by
    have hodd : valuation_int_part (bounded_height_framework.valuation_dichotomy_main.total_rank_sum D ((C.S C.root).w d) ((C.S C.root).δ d) u) = 0 :=
      hQ'.1.2 C.root |>.1 d
    rw [← maps_to_approx C.root, ← hBA.1]; exact hodd
  refine ⟨X, hX, h_log_height_nonneg_3, ?_, maps_to_approx⟩
  have htwo := one_d_propagation.sth_weight_two_eq_dir_weight_two (C.S C.root) d
  have aeval_homogeneous_scaling_span_integrality_transcendence : (C.S C.root).w d 2 < 1 := by rw [htwo]; simpa using (C.S C.root).small
  have hBC := (one_d_propagation.bound_under_permutation hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C C.root d).1
  have hnn := (hz C.root).2 d
  have hH := main_valuation_bound_theorem_valuation_map_and_derivation_transfer hG K F D u sub_equiv_inductive_4 ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    aeval_homogeneous_scaling_span_integrality_transcendence ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hT := hG.1.2.2.2.2.2 K F D u sub_equiv_inductive_4 ((C.S C.root).w d) ((C.S C.root).δ d) (C.q C.root d)
    aeval_homogeneous_scaling_span_integrality_transcendence ((C.S C.root).ap d) (C.frob C.root d) hBC hnn
  have hep := hH.2.2.1
  rw [(h_fderiv_dot C.root).2 d] at hep
  have group_action_jet_smoothness := (quadratic_form_valuation_upper_bounds ((C.S C.root).w d) u (sub_equiv_inductive_4.ne 0)).1
  rw [← maps_to_approx C.root, ← hBA.1]
  have intertwining_data : L ^ 7 ≠ 0 := pow_ne_zero 7 hL
  have h_log_le_sub_one : (L ^ 7) ^ 14 = L ^ 98 := by rw [← pow_mul]
  by_cases hN : witt_congruence_pair D ((C.S C.root).w d) u
  · obtain ⟨hR, hjs, -⟩ := hT.2.2 hN
    rw [hR, ← h_log_le_sub_one]
    set s := min_pair_ratio ((C.S C.root).w d) u
    set e := bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S C.root).w d) u
    have orthogonal_bracket_yields_scalar : s * e ≠ 0 := fun h0 => by rw [h0] at hjs; exact not_lt.2 zero_le hjs
    have h1 : (s * e) ^ 6 * bounded_height_framework.valuation_dichotomy_main.case_bound D ((C.S C.root).w d) ((C.S C.root).δ d) u ^ 8 <
        (s * e) ^ 14 := by
      rw [show (s * e) ^ 14 = (s * e) ^ 6 * (s * e) ^ (7 + 1) by rw [← pow_add]]
      exact mul_lt_mul_left_of_pos_valuation_map_and_derivation_transfer (pow_ne_zero 6 orthogonal_bracket_yields_scalar) (pow_lt_pow_succ_of_lt hjs 7)
    refine lt_of_lt_of_le h1 (pow_le_pow_left' ?_ 14)
    rw [hep]
    calc s * (s * L ^ 7) ≤ 1 * (1 * L ^ 7) := by gcongr
      _ = L ^ 7 := by rw [one_mul, one_mul]
  · obtain ⟨hs1, hR⟩ := hT.2.1 hN
    rw [hR, ← h_log_le_sub_one, hep]
    set s := min_pair_ratio ((C.S C.root).w d) u
    have h1 : s * (s * L ^ 7) < L ^ 7 :=
      calc s * (s * L ^ 7) ≤ 1 * (s * L ^ 7) := by gcongr
        _ = s * L ^ 7 := one_mul _
        _ < L ^ 7 := mul_lt_of_lt_one_left (zero_lt_iff.2 intertwining_data) hs1
    have := pow_lt_pow_succ_of_lt h1 13
    exact this

theorem existence_of_theta_element : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S y).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S y).base_valuation u ∧
      ∀ d, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S y).w d) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S y).w d) u) →
    ∀ L, L ≠ 0 → valuation_int_part L = 0 → (∀ y, (C.S y).base_valuation (lam D (sorted_index_map (C.S y).base_valuation u)) = L ∧
      ∀ d, (C.S y).w d (lam D (sorted_index_map ((C.S y).w d) u)) = L) →
    ∃ Θ, Θ ≠ 0 ∧ valuation_int_part Θ = 0 ∧ Θ < 1 ∧ ∀ y, bounded_height_framework.valuation_dichotomy_main.total_rank_sum D (C.S y).base_valuation (C.S y).δ0 u = Θ ^ 28 * L ^ 98 := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C hz L hL h_covering_condition h_fderiv_dot
  obtain ⟨X, hX, h_log_height_nonneg_3, h_x_upper_bound, maps_to_approx⟩ := existence_of_smaller_valuation_element hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C hz L hL h_covering_condition h_fderiv_dot
  obtain ⟨Θ, hΘ, h_int_part_zero, defect_bound_3, -⟩ := existence_of_minimal_element hX hL h_log_height_nonneg_3 h_covering_condition
  refine ⟨Θ, hΘ, h_int_part_zero, ?_, fun y => by rw [maps_to_approx y, defect_bound_3]⟩
  by_contra hc
  have h1 : (1 : Γ) ≤ Θ ^ 28 := by
    have := pow_le_pow_left' (not_lt.1 hc) 28
    rwa [one_pow] at this
  have h2 : L ^ 98 ≤ X := by
    rw [defect_bound_3]
    calc L ^ 98 = 1 * L ^ 98 := (one_mul _).symm
      _ ≤ Θ ^ 28 * L ^ 98 := mul_le_mul' h1 le_rfl
  exact absurd h_x_upper_bound (not_lt.2 h2)

theorem power_inequality_seventh_to_fourteenth {x Θ L : Γ} (hΘ : Θ ≤ 1) (h : x ^ 7 ≤ Θ ^ 4 * L ^ 7) :
    x ^ 14 ≤ Θ ^ 4 * L ^ 14 := by
  calc x ^ 14 = (x ^ 7) ^ 2 := by rw [← pow_mul]
    _ ≤ (Θ ^ 4 * L ^ 7) ^ 2 := pow_le_pow_left₀ zero_le h 2
    _ = (Θ ^ 4) ^ 2 * L ^ 14 := by rw [mul_pow, ← pow_mul L]
    _ ≤ Θ ^ 4 * L ^ 14 :=
      mul_le_mul' (by rw [sq]; exact mul_le_of_le_one_left' (pow_le_one₀ zero_le hΘ)) le_rfl

theorem power_inequality_second_to_fourteenth {x Θ L : Γ} (hΘ : Θ ≤ 1) (h : x ^ 2 = Θ * L ^ 2) :
    x ^ 14 ≤ Θ ^ 4 * L ^ 14 := by
  calc x ^ 14 = (x ^ 2) ^ 7 := by rw [← pow_mul]
    _ = Θ ^ 7 * L ^ 14 := by rw [h, mul_pow, ← pow_mul]
    _ ≤ Θ ^ 4 * L ^ 14 := mul_le_mul' (pow_le_pow_right_of_le_one' hΘ (by norm_num)) le_rfl

theorem power_inequality_scaled_bound {t y Θ L : Γ} (h : y ^ 14 ≤ Θ ^ 4 * L ^ 14) :
    (t * y ^ 2) ^ 7 ≤ t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
  calc (t * y ^ 2) ^ 7 = t ^ 7 * y ^ 14 := by rw [mul_pow, ← pow_mul]
    _ ≤ t ^ 7 * (Θ ^ 4 * L ^ 14) := mul_le_mul' le_rfl h
    _ = t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by rw [← pow_mul L, mul_assoc]

theorem power_inequality_triple_product {t b x Θ L : Γ} (hb : b ^ 7 ≤ Θ ^ 4) (hx : x ^ 7 ≤ Θ ^ 4 * L ^ 7)
    (hΘ : Θ ≤ 1) : (t * (b * L * x)) ^ 7 ≤ t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
  have h4 : Θ ^ 4 ≤ 1 := pow_le_one₀ zero_le hΘ
  calc (t * (b * L * x)) ^ 7 = t ^ 7 * b ^ 7 * L ^ 7 * x ^ 7 := by simp only [mul_pow]; ac_rfl
    _ ≤ t ^ 7 * Θ ^ 4 * L ^ 7 * (Θ ^ 4 * L ^ 7) := by gcongr
    _ ≤ t ^ 7 * Θ ^ 4 * L ^ 7 * (1 * L ^ 7) := by gcongr
    _ = t ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
      rw [one_mul, mul_assoc (t ^ 7 * Θ ^ 4), ← pow_add, ← pow_mul]

theorem bilinear_form_symmetry_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : submodule_x D δ q g h = submodule_x D δ q h g := by
  unfold submodule_x
  rw [antisymmetry_valuation_map_and_derivation_transfer D δ g h]
  ring

theorem bilinear_form_valuation_bound_valuation_map_and_derivation_transfer {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (frob : q_add_mul_structure w δ q) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (submodule_x D δ q g h) ≤ size D w δ g h ^ 2 := by
  have h_nhds_self : w (q g / g ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hg) 2)]
    exact frob.bound g
  have to_rat_alg_hom : w (q h / h ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hh) 2)]
    exact frob.bound h
  have h_sum_identity : w (delta_symbol_half D δ g h) ≤ size D w δ g h := le_max_left _ _
  have sc_from_growth : w (derivative_ratio_valuation_dichotomy_main D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have twisted_eval_teichmuller_eval_continuity : w (derivative_ratio_valuation_dichotomy_main D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  unfold submodule_x
  refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le h_sum_identity 2
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q g / g ^ 2) * w (derivative_ratio_valuation_dichotomy_main D h) ^ 2 ≤ 1 * (size D w δ g h * size D w δ g h) :=
          mul_le_mul' h_nhds_self (by rw [sq]; exact mul_le_mul' twisted_eval_teichmuller_eval_continuity twisted_eval_teichmuller_eval_continuity)
      _ = _ := one_mul _
  · rw [map_mul, map_pow, sq (size D w δ g h)]
    calc w (q h / h ^ 2) * w (derivative_ratio_valuation_dichotomy_main D g) ^ 2 ≤ 1 * (size D w δ g h * size D w δ g h) :=
          mul_le_mul' to_rat_alg_hom (by rw [sq]; exact mul_le_mul' sc_from_growth sc_from_growth)
      _ = _ := one_mul _
  · rw [map_mul, sq]; exact mul_le_mul' sc_from_growth twisted_eval_teichmuller_eval_continuity

theorem valuation_bound_inverse_argument {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (norm_bound_via_real_span : approximation_sequence 2 w δ) (exists_lift_with_decomposition : w 2 ≠ 0)
    {x k : F} (hx : x ≠ 0) (hk : k ≠ 0) :
    w (delta_symbol_half D δ (1 / x) k) ≤ max (w (delta_symbol_half D δ x k)) (w (derivative_ratio_valuation_dichotomy_main D k)) := by
  have a := valuation_bound_sum_reciprocal D norm_bound_via_real_span exists_lift_with_decomposition hx hk
  have e : delta_symbol_half D δ (1 / x) k = (delta_symbol_half D δ x k + delta_symbol_half D δ (1 / x) k) - delta_symbol_half D δ x k := by ring
  rw [e]
  exact (w.map_sub _ _).trans (max_le (le_max_of_le_right a) (le_max_left _ _))

theorem valuation_seventh_power_sum_bound {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ^ 7 ≤ M) (hb : w b ^ 7 ≤ M) : w (a + b) ^ 7 ≤ M := by
  refine (pow_le_pow_left₀ zero_le (w.map_add a b) 7).trans ?_
  rcases le_total (w a) (w b) with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem valuation_seventh_power_diff_bound {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ^ 7 ≤ M) (hb : w b ^ 7 ≤ M) : w (a - b) ^ 7 ≤ M := by
  rw [sub_eq_add_neg]
  exact valuation_seventh_power_sum_bound ha (by rw [Valuation.map_neg]; exact hb)

theorem valuation_max_power_bound_valuation_map_and_derivation_transfer {c x y K : Γ} {n : ℕ} (hx : (c * x) ^ n ≤ K) (hy : (c * y) ^ n ≤ K) :
    (c * max x y) ^ n ≤ K := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem derivation_algebraic_identity_four_tuple {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {b : Fin 4 → F} (hb : ∀ i, b i ≠ 0) (hsum : b 0 + b 1 + b 2 + b 3 = 0)
    (hs0 : b 0 + b 1 ≠ 0) :
    weight_function_sum_of_ratios D b * (((b 0 + b 1) / b 3 + -b 1 / b 3) * (1 + (b 0 + b 1) / b 3)) =
      (b 0 + b 1) / b 3 * ((1 + 2 * ((b 0 + b 1) / b 3) + -b 1 / b 3) *
        derivative_ratio_valuation_dichotomy_main D ((b 0 + b 1) / b 3) - (1 + (b 0 + b 1) / b 3) * derivative_ratio_valuation_dichotomy_main D (-b 1 / b 3)) := by
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have e2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination hsum
  have b_sum_ne_zero : b 0 + b 1 + b 3 ≠ 0 := by
    intro h; apply h2; rw [e2, h, neg_zero]
  unfold weight_function_sum_of_ratios
  rw [one_d_propagation.derivation_valuation_div D h0 h1, one_d_propagation.derivation_valuation_div D h2 h3,
    one_d_propagation.derivation_valuation_div D hs0 h3, neg_div, negation_symmetry_valuation_map_and_derivation_transfer,
    one_d_propagation.derivation_valuation_div D h1 h3]
  rw [e2]
  unfold derivative_ratio_valuation_dichotomy_main
  simp only [map_neg, map_add]
  field_simp
  ring

theorem field_element_polynomial_identity {F : Type} [Field F] {β U a l g weighted_summable_submodule zmod_two linear_combination_def_weighted_triple_approximation local_index_type : F} (hU : U ≠ 0)
    (hg : g * ((β + U) * (1 + β)) = β * ((1 + 2 * β + U) * a - (1 + β) * l))
    (hX : linear_combination_def_weighted_triple_approximation = β ^ 2 * weighted_summable_submodule + β * l * (a - l))
    (hY : local_index_type = (β / U) ^ 2 * zmod_two + β / U * -l * ((a - l) - -l)) :
    l * g * ((β + U) * (1 + β)) = linear_combination_def_weighted_triple_approximation - U ^ 2 * local_index_type - 2 * (β ^ 2 * weighted_summable_submodule) +
      β ^ 2 * (zmod_two + weighted_summable_submodule - l ^ 2) + 2 * (β * l * (β * a)) := by
  rw [show l * g * ((β + U) * (1 + β)) = l * (g * ((β + U) * (1 + β))) by ring, hg, hX, hY]
  field_simp
  ring

theorem derivation_scaled_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (s : Fin 4 → F) (h1b : 1 + (s 0 + s 1) / s 3 ≠ 0) :
    normalized_cross_term D δ q s * (1 + (s 0 + s 1) / s 3) ^ 2 =
      ((s 0 + s 1) / s 3) ^ 2 * submodule_x D δ q (-s 1 / s 3) ((s 0 + s 1) / s 3) +
      (s 0 + s 1) / s 3 * derivative_ratio_valuation_dichotomy_main D (-s 1 / s 3) * (derivative_ratio_valuation_dichotomy_main D ((s 0 + s 1) / s 3) - derivative_ratio_valuation_dichotomy_main D (-s 1 / s 3)) := by
  unfold normalized_cross_term; dsimp only
  exact div_mul_cancel₀ _ (pow_ne_zero 2 h1b)

theorem valuation_bound_sum (hG : bounded_by_power_set) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    {w : Valuation F Γ} {δ q : F → F} (h2 : w 2 < 1) (norm_bound_via_real_span : approximation_sequence 2 w δ) (frob : q_add_mul_structure w δ q)
    {U β : F} (hU : U ≠ 0) (hβ : β ≠ 0) :
    w (submodule_x D δ q (1 / U) (β / U) + submodule_x D δ q U β - derivative_ratio_valuation_dichotomy_main D U ^ 2) ≤
      w 2 * max (w (delta_symbol_half D δ U β)) (max (w (derivative_ratio_valuation_dichotomy_main D U)) (w (derivative_ratio_valuation_dichotomy_main D β))) ^ 2 := by
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have exists_lift_with_decomposition : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_pow_le_pow_6
  have h_l_zero := hG.1.1.2.1 K F D u hu w δ q h2 norm_bound_via_real_span frob
  have hiU : 1 / U ≠ 0 := one_div_ne_zero hU
  have coord_proj_neg : derivative_ratio_valuation_dichotomy_main D (1 / U) = -derivative_ratio_valuation_dichotomy_main D U := by
    rw [one_div]; exact one_d_propagation.derivation_inverse_negation_valuation_injectivity_and_permutation_symmetry D hU
  have wi : w (derivative_ratio_valuation_dichotomy_main D (1 / U)) = w (derivative_ratio_valuation_dichotomy_main D U) := by rw [coord_proj_neg, Valuation.map_neg]
  have h_aux_3 : w (delta_symbol_half D δ U β) ≤ max (w (delta_symbol_half D δ U β)) (max (w (derivative_ratio_valuation_dichotomy_main D U)) (w (derivative_ratio_valuation_dichotomy_main D β))) :=
    le_max_left _ _
  have mU : w (derivative_ratio_valuation_dichotomy_main D U) ≤ max (w (delta_symbol_half D δ U β)) (max (w (derivative_ratio_valuation_dichotomy_main D U)) (w (derivative_ratio_valuation_dichotomy_main D β))) :=
    le_max_of_le_right (le_max_left _ _)
  have power_bound_formula : w (derivative_ratio_valuation_dichotomy_main D β) ≤ max (w (delta_symbol_half D δ U β)) (max (w (derivative_ratio_valuation_dichotomy_main D U)) (w (derivative_ratio_valuation_dichotomy_main D β))) :=
    le_max_of_le_right (le_max_right _ _)
  have pair_element_weight_bound : w (delta_symbol_half D δ (1 / U) β) ≤ max (w (delta_symbol_half D δ U β)) (max (w (derivative_ratio_valuation_dichotomy_main D U)) (w (derivative_ratio_valuation_dichotomy_main D β))) :=
    (valuation_bound_inverse_argument D norm_bound_via_real_span exists_lift_with_decomposition hU hβ).trans (max_le h_aux_3 power_bound_formula)
  have size_bound : size D w δ U β ≤ max (w (delta_symbol_half D δ U β)) (max (w (derivative_ratio_valuation_dichotomy_main D U)) (w (derivative_ratio_valuation_dichotomy_main D β))) :=
    max_le h_aux_3 (max_le mU power_bound_formula)
  have size_bound_max : size D w δ (1 / U) β ≤ max (w (delta_symbol_half D δ U β)) (max (w (derivative_ratio_valuation_dichotomy_main D U)) (w (derivative_ratio_valuation_dichotomy_main D β))) :=
    max_le pair_element_weight_bound (max_le (wi ▸ mU) power_bound_formula)
  have h_size_bound_9 : size D w δ β (1 / U) ≤ max (w (delta_symbol_half D δ U β)) (max (w (derivative_ratio_valuation_dichotomy_main D U)) (w (derivative_ratio_valuation_dichotomy_main D β))) := by
    refine max_le ?_ (max_le power_bound_formula (wi ▸ mU))
    rw [antisymmetry_valuation_map_and_derivation_transfer D δ β (1 / U), Valuation.map_neg]; exact pair_element_weight_bound
  have h_size_bound_13 : size D w δ (1 / U) (1 / U) ≤
      max (w (delta_symbol_half D δ U β)) (max (w (derivative_ratio_valuation_dichotomy_main D U)) (w (derivative_ratio_valuation_dichotomy_main D β))) := by
    refine max_le ?_ (max_le (wi ▸ mU) (wi ▸ mU))
    have : delta_symbol_half D δ (1 / U) (1 / U) = 0 := by
      unfold delta_symbol_half; rw [one_d_propagation.symbol_vanishing_diagonal]; simp
    rw [this, map_zero]; exact zero_le
  have h_size_bound_8 : size D w δ 1 β ≤ max (w (delta_symbol_half D δ U β)) (max (w (derivative_ratio_valuation_dichotomy_main D U)) (w (derivative_ratio_valuation_dichotomy_main D β))) := by
    refine max_le ((unit_bound_valuation_map_and_derivation_transfer D norm_bound_via_real_span exists_lift_with_decomposition β).trans power_bound_formula) (max_le ?_ power_bound_formula)
    have : derivative_ratio_valuation_dichotomy_main D 1 = 0 := by unfold derivative_ratio_valuation_dichotomy_main; rw [Derivation.map_one_eq_zero, zero_div]
    rw [this, map_zero]; exact zero_le
  have e1 := (h_l_zero β (1 / U) (1 / U) hβ hiU hiU).1
  have e2 := (h_l_zero (1 / U) (1 / U) (1 / U) hiU hiU hiU).2.2.1
  have ratio_bilinear_derivation_difference := (h_l_zero U β (1 / U) hU hβ hiU).1
  have bounded_rational_projection_from_linear_map := (h_l_zero 1 β 1 one_ne_zero hβ one_ne_zero).1
  rw [mul_one_div_cancel hU] at ratio_bilinear_derivation_difference
  rw [mul_one] at bounded_rational_projection_from_linear_map
  rw [wi, coord_proj_neg, neg_sq] at e2
  have aeval_valuation_one_preserved : submodule_x D δ q (1 / U) (β / U) = submodule_x D δ q (β * (1 / U)) (1 / U) := by
    rw [bilinear_form_symmetry_valuation_map_and_derivation_transfer, mul_one_div]
  have truncated_expansion : submodule_x D δ q β (1 / U) = submodule_x D δ q (1 / U) β := bilinear_form_symmetry_valuation_map_and_derivation_transfer D δ q _ _
  have e : submodule_x D δ q (1 / U) (β / U) + submodule_x D δ q U β - derivative_ratio_valuation_dichotomy_main D U ^ 2 =
      (submodule_x D δ q (β * (1 / U)) (1 / U) - submodule_x D δ q β (1 / U) - submodule_x D δ q (1 / U) (1 / U)) +
      (submodule_x D δ q (1 / U) (1 / U) - derivative_ratio_valuation_dichotomy_main D U ^ 2) -
      (submodule_x D δ q 1 β - submodule_x D δ q U β - submodule_x D δ q (1 / U) β) -
      (submodule_x D δ q 1 β - submodule_x D δ q 1 β - submodule_x D δ q 1 β) := by
    rw [aeval_valuation_one_preserved, truncated_expansion]; ring
  rw [e]
  refine w.map_sub_le (w.map_sub_le (w.map_add_le ?_ ?_) ?_) ?_
  · exact e1.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le h_size_bound_9 h_size_bound_13) 2))
  · exact e2.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le mU 2))
  · exact ratio_bilinear_derivation_difference.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le size_bound size_bound_max) 2))
  · exact bounded_rational_projection_from_linear_map.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (max_le h_size_bound_8 h_size_bound_8) 2))

example {Θ : Γ} (h : Θ ≤ 1) : Θ ^ 7 ≤ Θ ^ 4 := pow_le_pow_right_of_le_one' h (by norm_num)
example {t : Γ} (h : t ≤ 1) : t ^ 7 ≤ 1 := pow_le_one₀ zero_le h

theorem valuation_seventh_power_bound_valuation_map_and_derivation_transfer_3 (hG : bounded_by_power_set) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : bounded_height_framework.valuation_dichotomy_main.sub_equiv_inductive D u)
    {w : Valuation F Γ} {δ q : F → F} {L Θ : Γ} (h : one_condition_def D w δ q u L Θ)
    (hO : One D w δ u L Θ) (eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u = 1) :
    w (weight_function_sum_of_ratios D u) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 7 := by
  obtain ⟨h2, norm_bound_via_real_span, frob, -, norm_sq_eq_x, hnn, -, l_pos, -, h_matrix_eq, -, -, h_defect_lower_bound⟩ := h
  obtain ⟨is_homogeneous, hs, one_le_h, -⟩ := hO
  have h0 := hu.ne 0; have h1 := hu.ne 1; have h2' := hu.ne 2; have h3 := hu.ne 3
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rw [map_ofNat, map_zero] at h
    exact h
  have exists_lift_with_decomposition : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h_pow_le_pow_6
  have j_pow_eq_inv : w 2 ≤ 1 := h2.le
  have h_theta_le_one : Θ ≤ 1 := h_defect_lower_bound.le
  have hle := one_d_propagation.valuation_entry_le_max w u
  have quadratic_form_real_part_nonnegativity : norm_sup w u ≠ 0 := ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff w).2 h0) (hle 0))
  have exists_orthogonal_nilpotent_element : min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) = norm_sup w u := by
    unfold min_pair_ratio at eval2_homogeneous_scaling_compatible_embedding_lifting; rwa [div_eq_one_iff_eq quadratic_form_real_part_nonnegativity] at eval2_homogeneous_scaling_compatible_embedding_lifting
  have m_zero_one_eq_zero : max (w (u 0)) (w (u 1)) = norm_sup w u := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have := min_le_left (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [exists_orthogonal_nilpotent_element] at this
  have max_kronecker_eq_norm : max (w (u 2)) (w (u 3)) = norm_sup w u := by
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    have := min_le_right (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3)))
    rwa [exists_orthogonal_nilpotent_element] at this
  have b_sum_neg : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have h_s2_le : w (u 2 + u 3) < norm_sup w u := by rw [b_sum_neg, Valuation.map_neg]; exact hs
  have h_upper_unipotent_apply : w (u 0) = w (u 1) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [m_zero_one_eq_zero] at this; rw [this] at hs; exact lt_irrefl _ hs
  have h_log_sum_two_three : w (u 2) = w (u 3) := by
    by_contra hc
    have := w.map_add_of_distinct_val hc
    rw [max_kronecker_eq_norm] at this; rw [this] at h_s2_le; exact lt_irrefl _ h_s2_le
  have base_valuation : w (u 0) = norm_sup w u := by rw [← m_zero_one_eq_zero, h_upper_unipotent_apply, max_self]
  have period_matrix_col0 : w (u 1) = norm_sup w u := by rw [← h_upper_unipotent_apply]; exact base_valuation
  have h_w_eval_eq_norm : w (u 2) = norm_sup w u := by rw [← max_kronecker_eq_norm, h_log_sum_two_three, max_self]
  have weight_vector_root_height_bounds_3_3 : w (u 3) = norm_sup w u := by rw [← h_log_sum_two_three]; exact h_w_eval_eq_norm
  have wall : ∀ i, w (u i) = norm_sup w u := by
    intro i; fin_cases i
    exacts [base_valuation, period_matrix_col0, h_w_eval_eq_norm, weight_vector_root_height_bounds_3_3]
  have rat : ∀ i j, w (u i / u j) = 1 := fun i j => by rw [map_div₀, wall i, wall j, div_self quadratic_form_real_part_nonnegativity]
  have hc : w (u 0 + u 1) < w (u 1) := by rw [period_matrix_col0]; exact hs
  have sorted_index_id : sorted_index_map w u = u := by unfold sorted_index_map; simp [h_upper_unipotent_apply, h_log_sum_two_three]
  rw [sorted_index_id] at is_homogeneous one_le_h
  obtain ⟨-, c2, matrix_divisibility_implies_subspace_preservation, -, shifted_cl_index⟩ := one_le_h weight_vector_root_height_bounds_3_3
  rw [if_pos hc, rat 1 3, mul_one] at shifted_cl_index
  rw [rat 1 3, one_pow, div_one, map_mul, rat 0 1, one_mul, map_pow] at matrix_divisibility_implies_subspace_preservation
  have h_deriv_on_ratfunc : max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ≤ Θ ^ 4 :=
    max_le (mul_le_of_le_one_left' (pow_le_one₀ zero_le j_pow_eq_inv))
      (pow_le_pow_right_of_le_one' h_theta_le_one (by norm_num))
  have h_theta_pow_bound : Θ ^ 4 ≤ 1 := pow_le_one₀ zero_le h_theta_le_one
  have power_ineq : w ((u 0 + u 1) / u 3) ^ 7 ≤ Θ ^ 4 := c2.trans h_deriv_on_ratfunc
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have beta_ne_zero : ((u 0 + u 1) / u 3) ≠ 0 := div_ne_zero hs0 h3
  have h_bound_26 : (-u 1 / u 3) ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hl : derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) = lam D u := by
    rw [neg_div, negation_symmetry_valuation_map_and_derivation_transfer]; rfl
  have wl : w (derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3)) = L := by rw [hl, is_homogeneous]
  have h_lam_nonneg : lam D u ≠ 0 := fun e => l_pos (by rw [← is_homogeneous, e, map_zero])
  have formal_deriv_coeff : w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7 ≤ Θ ^ 4 * L ^ 7 := by
    have e : derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) = ratio_over_lam D u * lam D u := by
      unfold ratio_over_lam; exact (div_mul_cancel₀ _ h_lam_nonneg).symm
    rw [e, map_mul, is_homogeneous, mul_pow]
    exact mul_le_mul' (matrix_divisibility_implies_subspace_preservation.trans h_deriv_on_ratfunc) le_rfl
  have h_seventh_power_bound : w (((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3)) ^ 7 ≤ Θ ^ 4 * L ^ 7 := by
    have e := derivation_ratio_identity_valuation_map_and_derivation_transfer D hu.ne hs0
    have e' : ((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) = ((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D (-u 1 / u
        3) + u 1 / u 3 * (u 0 / u 1 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) := by
      rw [← e]; ring
    rw [e']
    refine valuation_seventh_power_sum_bound ?_ ?_
    · rw [map_mul, wl, mul_pow]; exact mul_le_mul' power_ineq le_rfl
    · rw [map_mul, map_mul, rat 1 3, rat 0 1, one_mul, one_mul]; exact formal_deriv_coeff
  have h_product_bound_5 : (w ((u 0 + u 1) / u 3) * w (delta_symbol_half D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) ^ 14 ≤ Θ ^ 4 * L
      ^ 14 := by
    have ratio_term_eq : u 1 * sum_ratio_term D δ u = ((u 0 + u 1) / u 3) * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
      unfold sum_ratio_term; field_simp
    rw [ratio_term_eq, map_div₀, is_homogeneous, div_pow] at shifted_cl_index
    have w_sq_eq : w (((u 0 + u 1) / u 3) * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 = Θ * L ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 l_pos)).1 shifted_cl_index
    have delta_norm_cubed := valuation_bound_difference_neg D norm_bound_via_real_span exists_lift_with_decomposition (div_ne_zero h1 h3) beta_ne_zero
    rw [← neg_div] at delta_norm_cubed
    have h_card_sum : w ((u 0 + u 1) / u 3) * w (delta_symbol_half D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
        max (w (((u 0 + u 1) / u 3) * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (((u 0 + u 1) / u
            3) * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3))) := by
      rw [← map_mul]
      have e : ((u 0 + u 1) / u 3) * delta_symbol_half D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) = ((u 0 + u 1) / u 3)
          * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3) +
          ((u 0 + u 1) / u 3) * (delta_symbol_half D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) - delta_symbol_half D δ (u 1 / u 3) ((u 0
              + u 1) / u 3)) := by ring
      rw [e]
      refine (w.map_add _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul, map_mul]; exact mul_le_mul' le_rfl delta_norm_cubed
    refine (pow_le_pow_left₀ zero_le h_card_sum 14).trans ?_
    rcases le_total (w (((u 0 + u 1) / u 3) * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (((u 0 +
        u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3))) with hh | hh
    · rw [max_eq_right hh]; exact power_inequality_seventh_to_fourteenth h_theta_le_one h_seventh_power_bound
    · rw [max_eq_left hh]; exact power_inequality_second_to_fourteenth h_theta_le_one w_sq_eq
  have valuation_bound_16 : (w ((u 0 + u 1) / u 3) * w (derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3))) ^ 14 ≤ Θ ^ 4 * L ^ 14 :=
    power_inequality_seventh_to_fourteenth h_theta_le_one (by rw [wl, mul_pow]; exact mul_le_mul' power_ineq le_rfl)
  have h_w_pow_bound : (w ((u 0 + u 1) / u 3) * w (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3))) ^ 14 ≤ Θ ^ 4 * L ^ 14 :=
    power_inequality_seventh_to_fourteenth h_theta_le_one (by rw [← map_mul]; exact h_seventh_power_bound)
  have hM : (w ((u 0 + u 1) / u 3) * max (w (delta_symbol_half D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w (derivative_ratio_valuation_dichotomy_main
      D (-u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3))))) ^ 14 ≤
      Θ ^ 4 * L ^ 14 := valuation_max_power_bound_valuation_map_and_derivation_transfer h_product_bound_5 (valuation_max_power_bound_valuation_map_and_derivation_transfer valuation_bound_16 h_w_pow_bound)

  have hK : w 2 ^ 49 * bounded_height_framework.valuation_dichotomy_main.total_rank_sum D w δ u = (w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7) ^ 7 := by
    rw [h_matrix_eq]; simp only [mul_pow, ← pow_mul, mul_assoc, Nat.reduceMul]
  have projection_bound : witt_congruence_pair D w u := ⟨hnn, hc, by rw [weight_vector_root_height_bounds_3_3, ← period_matrix_col0]; exact hc⟩
  have hac := one_d_propagation.is_swap_composition_valuation_injectivity_and_permutation_symmetry u
  have witt_congruence_pair_2 : witt_congruence_pair D w (swap_last_two u) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [one_d_propagation.invariance_valuation_injectivity_and_permutation_symmetry_2, hac, one_d_propagation.perm_invariance_valuation_injectivity_and_permutation_symmetry]
      exact hnn
    · show w (u 2 + u 3) < w (u 3)
      rw [weight_vector_root_height_bounds_3_3]; exact h_s2_le
    · show w (u 2 + u 3) < w (u 1)
      rw [period_matrix_col0]; exact h_s2_le
  have valuation_bound_submodule : w (normalized_cross_term D δ q u) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := norm_sq_eq_x 1 (normalized_cross_term D δ q u / u 0)
    simp only [Equiv.Perm.coe_one, Function.comp_id] at n
    have n' := n (Or.inl ⟨projection_bound, rfl⟩)
    rw [hK] at n'
    unfold valuation_lt_r at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have mv_polynomial_split_var_equiv : (∏ i, u i) ^ 2 * (normalized_cross_term D δ q u / u 0) ^ 7 / u 0 =
        normalized_cross_term D δ q u ^ 7 * ((u 1 / u 0) ^ 2 * (u 2 / u 0) ^ 2 * (u 3 / u 0) ^ 2) := by
      rw [Fin.prod_univ_four]; field_simp
    rw [mv_polynomial_split_var_equiv] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have N2 : w (normalized_cross_term D δ q (swap_last_two u)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have n := norm_sq_eq_x (swap 0 2 * swap 1 3) (normalized_cross_term D δ q (swap_last_two u) / swap_last_two u 0)
    rw [← hac] at n
    have n' := n (Or.inl ⟨witt_congruence_pair_2, rfl⟩)
    rw [hK] at n'
    unfold valuation_lt_r at n'
    have V := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).1 n'
    have mv_polynomial_split_var_equiv : (∏ i, swap_last_two u i) ^ 2 * (normalized_cross_term D δ q (swap_last_two u) / swap_last_two u 0) ^ 7 / swap_last_two u 0 =
        normalized_cross_term D δ q (swap_last_two u) ^ 7 * ((u 3 / u 2) ^ 2 * (u 0 / u 2) ^ 2 * (u 1 / u 2) ^ 2) := by
      rw [Fin.prod_univ_four]
      show (u 2 * u 3 * u 0 * u 1) ^ 2 * (normalized_cross_term D δ q (swap_last_two u) / u 2) ^ 7 / u 2 = _
      field_simp
    rw [mv_polynomial_split_var_equiv] at V
    simp only [map_mul, map_pow, rat, one_pow, mul_one] at V
    exact V
  have levitation_product_derivation : 1 + ((u 0 + u 1) / u 3) = -u 2 / u 3 := by
    field_simp; linear_combination b_sum_neg
  have h1b : 1 + ((u 0 + u 1) / u 3) ≠ 0 := by rw [levitation_product_derivation]; exact div_ne_zero (neg_ne_zero.2 h2') h3
  have h_w_inv_one_plus_b : w (1 + ((u 0 + u 1) / u 3)) = 1 := by rw [levitation_product_derivation, neg_div, Valuation.map_neg, rat]
  have h_frac_identity : ((u 0 + u 1) / u 3) + (-u 1 / u 3) = u 0 / u 3 := by ring
  have h_w_eq_one : w (((u 0 + u 1) / u 3) + (-u 1 / u 3)) = 1 := by rw [h_frac_identity, rat]
  have tail_zero_implies_bounded : w (-u 1 / u 3) = 1 := by rw [neg_div, Valuation.map_neg, rat]
  have hX := derivation_scaled_identity D δ q u h1b
  have hY := derivation_scaled_identity D δ q (swap_last_two u)
    (show 1 + (u 2 + u 3) / u 1 ≠ 0 by
      rw [show 1 + (u 2 + u 3) / u 1 = -u 0 / u 1 by
        field_simp; linear_combination hu.eq.symm.trans (Fin.sum_univ_four u) |>.symm]
      exact div_ne_zero (neg_ne_zero.2 h0) h1)

  simp only [show swap_last_two u 0 = u 2 from rfl, show swap_last_two u 1 = u 3 from rfl,
    show swap_last_two u 3 = u 1 from rfl] at hY
  have h_neg_ratio : -u 3 / u 1 = 1 / (-u 1 / u 3) := by field_simp
  have h_ratio_eq_2 : (u 2 + u 3) / u 1 = ((u 0 + u 1) / u 3) / (-u 1 / u 3) := by
    rw [b_sum_neg]; field_simp
  have coord_proj_neg : derivative_ratio_valuation_dichotomy_main D (1 / (-u 1 / u 3)) = -derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) := by
    rw [one_div]; exact one_d_propagation.derivation_inverse_negation_valuation_injectivity_and_permutation_symmetry D h_bound_26
  have coord_proj_subtraction : derivative_ratio_valuation_dichotomy_main D (((u 0 + u 1) / u 3) / (-u 1 / u 3)) = derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) - derivative_ratio_valuation_dichotomy_main D (-u 1 / u
      3) :=
    one_d_propagation.derivation_valuation_div D beta_ne_zero h_bound_26
  rw [h_neg_ratio, h_ratio_eq_2, coord_proj_neg, coord_proj_subtraction] at hY
  have h_coeff_sum_bound : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hg := derivation_algebraic_identity_four_tuple D hu.ne h_coeff_sum_bound hs0
  have log_bound := field_element_polynomial_identity h_bound_26 hg hX hY
  have g23_has_valuation_one : w (normalized_cross_term D δ q u * (1 + ((u 0 + u 1) / u 3)) ^ 2) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 :=
      by
    rw [map_mul, map_pow, h_w_inv_one_plus_b, one_pow, mul_one]; exact valuation_bound_submodule
  have product_le_exponential : w ((-u 1 / u 3) ^ 2 * (normalized_cross_term D δ q (swap_last_two u) * (1 + ((u 0 + u 1) / u 3) / (-u 1 / u 3))
      ^ 2)) ^ 7 ≤
      w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    have e : 1 + ((u 0 + u 1) / u 3) / (-u 1 / u 3) = -u 0 / u 1 := by
      field_simp; ring
    rw [map_mul, map_pow, tail_zero_implies_bounded, one_pow, one_mul, map_mul, map_pow, e, neg_div, Valuation.map_neg,
      rat, one_pow, mul_one]
    exact N2
  have f1 := bilinear_form_valuation_bound_valuation_map_and_derivation_transfer D frob h_bound_26 beta_ne_zero
  have card_le_two_pow_threshold : w (2 * (((u 0 + u 1) / u 3) ^ 2 * submodule_x D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3))) ^ 7 ≤ w
      2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (power_inequality_scaled_bound hM)
    rw [map_mul, map_mul, map_pow, mul_pow]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl f1)
  have hE := valuation_bound_sum hG hu h2 norm_bound_via_real_span frob h_bound_26 beta_ne_zero
  have complex_expression_le_bound : w (((u 0 + u 1) / u 3) ^ 2 * (submodule_x D δ q (1 / (-u 1 / u 3)) (((u 0 + u 1) / u 3) / (-u
      1 / u 3)) + submodule_x D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) -
      derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) ^ 2)) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    refine le_trans (pow_le_pow_left₀ zero_le ?_ 7) (power_inequality_scaled_bound hM)
    rw [map_mul, map_pow, mul_pow]
    calc w ((u 0 + u 1) / u 3) ^ 2 * w (submodule_x D δ q (1 / (-u 1 / u 3)) (((u 0 + u 1) / u 3) / (-u 1
        / u 3)) + submodule_x D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) ^ 2)
        ≤ w ((u 0 + u 1) / u 3) ^ 2 * (w 2 * max (w (delta_symbol_half D δ (-u 1 / u 3) ((u 0 + u 1) / u 3))) (max
            (w (derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3)))) ^ 2) :=
          mul_le_mul' le_rfl hE
      _ = _ := by ac_rfl
  have bound_le_two_pow_threshold : w (2 * (((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) * (((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D ((u 0 + u
      1) / u 3)))) ^ 7 ≤ w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 := by
    rw [map_mul, map_mul, map_mul, wl]
    exact power_inequality_triple_product power_ineq h_seventh_power_bound h_theta_le_one
  have h_extra_10 := valuation_seventh_power_sum_bound (valuation_seventh_power_sum_bound (valuation_seventh_power_diff_bound (valuation_seventh_power_diff_bound g23_has_valuation_one product_le_exponential)
    card_le_two_pow_threshold) complex_expression_le_bound) bound_le_two_pow_threshold
  rw [← log_bound] at h_extra_10
  simp only [map_mul, wl, h_w_eq_one, h_w_inv_one_plus_b, mul_one, mul_pow] at h_extra_10
  have e : w 2 ^ 7 * Θ ^ 4 * (L ^ 2) ^ 7 = w 2 ^ 7 * Θ ^ 4 * L ^ 7 * L ^ 7 := by
    rw [← pow_mul, mul_assoc (w 2 ^ 7 * Θ ^ 4), ← pow_add]
  rw [e, mul_comm (L ^ 7)] at h_extra_10
  exact le_of_mul_le_mul_right h_extra_10 (pow_pos (zero_lt_iff.2 l_pos) 7)

theorem inductive_step_valuation_map_and_derivation_transfer : bounded_by_power_set → valuation_bound_property_valuation_dichotomy_main → core_predicate_holds fun {_ _} _ _ _ {D} u {_} C =>
    (∀ y, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D (C.S y).base_valuation u < bounded_height_framework.valuation_dichotomy_main.pair_sup D (C.S y).base_valuation u ∧
      ∀ d, bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D ((C.S y).w d) u < bounded_height_framework.valuation_dichotomy_main.pair_sup D ((C.S y).w d) u) →
    ∀ L Θ, (∀ y, (C.S y).base_valuation (lam D (sorted_index_map (C.S y).base_valuation u)) = L ∧
      ∀ d, (C.S y).w d (lam D (sorted_index_map ((C.S y).w d) u)) = L) →
    (∀ y, bounded_height_framework.valuation_dichotomy_main.total_rank_sum D (C.S y).base_valuation (C.S y).δ0 u = Θ ^ 28 * L ^ 98) →
    (∀ y, bounded_height_framework.valuation_geometric_conditions.def_property_L_Theta u (C.S y) L Θ) →
    ∀ y, bounded_height_framework.valuation_geometric_conditions.seventh_power_bound u (C.S y) L Θ := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C hz L Θ h_fderiv_dot h_matrix_eq hN y eval2_homogeneous_scaling_compatible_embedding_lifting
  obtain ⟨q0, zero_character_bounded_denominator⟩ := (one_d_propagation.derivation_valuation_power_bound_valuation_injectivity_and_permutation_symmetry hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y).1
  have h_lin_form_bound := (one_d_propagation.derivation_valuation_power_bound_valuation_injectivity_and_permutation_symmetry hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y).2 q0 zero_character_bounded_denominator
  have aeval_homogeneous_scaling_span_integrality_transcendence : (C.S y).base_valuation 2 < 1 := by simpa using (C.S y).small
  obtain ⟨hL, h_covering_condition, hΘ, h_int_part_zero, h_defect_lower_bound, hO, -⟩ := hN y
  exact valuation_seventh_power_bound_valuation_map_and_derivation_transfer_3 hG sub_equiv_inductive_4 ⟨aeval_homogeneous_scaling_span_integrality_transcendence, (C.S y).alpha_idempotent_on_projection, zero_character_bounded_denominator, h_lin_form_bound.1, h_lin_form_bound.2, (hz y).1, (h_fderiv_dot y).1, hL, h_covering_condition,
    h_matrix_eq y, hΘ, h_int_part_zero, h_defect_lower_bound⟩ hO eval2_homogeneous_scaling_compatible_embedding_lifting

end valuation_map_and_derivation_transfer

theorem main_implication_chain_holds_valuation_geometric_conditions : main_implication_chain_2_valuation_dichotomy_main_3 := by
  intro hG hQ K F _ _ _ _ _ D u sub_equiv_inductive_4 h_extra_12 B hB C x hx
  have hz := valuation_map_and_derivation_transfer.ordering_hypothesis_propagation hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C x hx
  obtain ⟨L, hL, h_covering_condition, h_fderiv_dot⟩ := valuation_map_and_derivation_transfer.existence_of_common_valuation_value hG hQ sub_equiv_inductive_4 h_extra_12 hB C hz
  obtain ⟨Θ, hΘ, h_int_part_zero, h_defect_lower_bound, h_matrix_eq⟩ :=
    valuation_map_and_derivation_transfer.existence_of_theta_element hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C hz L hL h_covering_condition h_fderiv_dot
  have hN : ∀ y, bounded_height_framework.valuation_geometric_conditions.def_property_L_Theta u (C.S y) L Θ := by
    intro y
    obtain ⟨q0, zero_character_bounded_denominator⟩ := (valuation_map_and_derivation_transfer.one_d_propagation.derivation_valuation_power_bound_valuation_injectivity_and_permutation_symmetry hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y).1
    have h_lin_form_bound := (valuation_map_and_derivation_transfer.one_d_propagation.derivation_valuation_power_bound_valuation_injectivity_and_permutation_symmetry hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y).2 q0 zero_character_bounded_denominator
    have aeval_homogeneous_scaling_span_integrality_transcendence : (C.S y).base_valuation 2 < 1 := by simpa using (C.S y).small
    refine ⟨hL, h_covering_condition, hΘ, h_int_part_zero, h_defect_lower_bound, ?_, fun e => ?_⟩
    · exact valuation_map_and_derivation_transfer.one_derivation_valuation_result hG sub_equiv_inductive_4
        ⟨aeval_homogeneous_scaling_span_integrality_transcendence, (C.S y).alpha_idempotent_on_projection, zero_character_bounded_denominator, h_lin_form_bound.1, h_lin_form_bound.2, (hz y).1, (h_fderiv_dot y).1, hL, h_covering_condition, h_matrix_eq y, hΘ, h_int_part_zero, h_defect_lower_bound⟩
    · have htwo := valuation_map_and_derivation_transfer.one_d_propagation.sth_weight_two_eq_dir_weight_two (C.S y) e
      have hBC := valuation_map_and_derivation_transfer.one_d_propagation.bound_under_permutation hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y e
      have hBA := (valuation_map_and_derivation_transfer.one_d_propagation.derivation_valuation_nonzero_bound hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C y e).1
      have h_eq_4 : (C.S y).w e 2 < 1 := by rw [htwo]; exact aeval_homogeneous_scaling_span_integrality_transcendence
      exact valuation_map_and_derivation_transfer.one_derivation_valuation_result hG sub_equiv_inductive_4
        ⟨h_eq_4, (C.S y).ap e, C.frob y e, hBC.1, hBC.2, (hz y).2 e, (h_fderiv_dot y).2 e, hL, h_covering_condition,
          hBA.trans (h_matrix_eq y), hΘ, h_int_part_zero, h_defect_lower_bound⟩
  exact ⟨L, Θ, fun y => ⟨hN y,
    valuation_map_and_derivation_transfer.inductive_step_valuation_map_and_derivation_transfer hG hQ K F D u sub_equiv_inductive_4 h_extra_12 B hB C hz L Θ h_fderiv_dot h_matrix_eq hN y⟩⟩

end bounded_height_framework.valuation_geometric_conditions
