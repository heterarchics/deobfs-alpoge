import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical


namespace reduction_valuation_ring_properties

section Ord

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (hC : conjecture_bundle_reduced_basis_valuation)
include hC

theorem field_valuation_mul {P : valuation_subring_data_reduced_basis_valuation k F} {m n : ℤ} {a b : F} (ha : P.upper_tail_sup m a) (hb : P.upper_tail_sup n b) :
    P.upper_tail_sup (m + n) (a * b) := by
  by_cases h0 : a = 0
  · left; simp [h0]
  by_cases h1 : b = 0
  · left; simp [h1]
  rcases ha with ha | ha
  · exact absurd ha h0
  rcases hb with hb | hb
  · exact absurd hb h1
  right
  rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio k F P a b h0 h1]
  omega

theorem zero_algebraMap (P : valuation_subring_data_reduced_basis_valuation k F) (c : k) : P.upper_tail_sup 0 (algebraMap k F c) := by
  by_cases h : c = 0
  · left; simp [h]
  · right; rw [hC.trivial_on_base k F P c h]

theorem iff_nonunits (P : valuation_subring_data_reduced_basis_valuation k F) : P.upper_tail_sup 0 (1 : F) := by
  simpa using zero_algebraMap hC P 1

omit hC [alg_closed_char_zero_with_transcendental_ext k F] in
theorem val_mono_valuation_algebraic_properties_3 {P : valuation_subring_data_reduced_basis_valuation k F} {m n : ℤ} {a : F} (h : P.upper_tail_sup n a) (hmn : m ≤ n) : P.upper_tail_sup m a :=
  h.imp id (fun h => le_trans hmn h)

theorem val_neg_valuation_algebraic_properties_3 {P : valuation_subring_data_reduced_basis_valuation k F} {n : ℤ} {a : F} (h : P.upper_tail_sup n a) : P.upper_tail_sup n (-a) := by
  have := field_valuation_mul hC (zero_algebraMap hC P (-1 : k)) h
  simpa using this

theorem val_sub_valuation_algebraic_properties_3 {P : valuation_subring_data_reduced_basis_valuation k F} {n : ℤ} {a b : F} (ha : P.upper_tail_sup n a) (hb : P.upper_tail_sup n b) :
    P.upper_tail_sup n (a - b) := by
  rw [sub_eq_add_neg]; exact hC.multiplicative_to_additive_valuation k F P n _ _ ha (val_neg_valuation_algebraic_properties_3 hC hb)

theorem valuation_pow_multiple {P : valuation_subring_data_reduced_basis_valuation k F} {n : ℤ} {a : F} (h : P.upper_tail_sup n a) (i : ℕ) :
    P.upper_tail_sup (i * n) (a ^ i) := by
  induction i with
  | zero => simpa using iff_nonunits hC P
  | succ i ih =>
    rw [pow_succ]
    convert field_valuation_mul hC ih h using 1
    push_cast; ring

theorem valuation_product_closure {P : valuation_subring_data_reduced_basis_valuation k F} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.upper_tail_sup 0 (f i)) : P.upper_tail_sup 0 (∏ i ∈ s, f i) :=
  Finset.prod_induction _ (P.upper_tail_sup 0) (fun a b ha hb => by simpa using field_valuation_mul hC ha hb)
    (iff_nonunits hC P) h

theorem valuation_sum_of_each_ge {P : valuation_subring_data_reduced_basis_valuation k F} {n : ℤ} {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.upper_tail_sup n (f i)) : P.upper_tail_sup n (∑ i ∈ s, f i) :=
  Finset.sum_induction _ (P.upper_tail_sup n) (fun a b ha hb => hC.multiplicative_to_additive_valuation k F P n a b ha hb) (Or.inl rfl) h

theorem val_one_eq {P : valuation_subring_data_reduced_basis_valuation k F} {a : F} {c : k} (h : P.upper_tail_sup 1 (a - algebraMap k F c)) :
    P.val a = c := by
  have hex : ∃ c : k, P.upper_tail_sup 1 (a - algebraMap k F c) := ⟨c, h⟩
  have frame_derivative_formula : P.val a = Classical.choose hex := by
    simp [valuation_subring_data_reduced_basis_valuation.val, hex]
  have hs := Classical.choose_spec hex
  rw [frame_derivative_formula]
  by_contra kernel_nonzero
  have h2 : P.upper_tail_sup 1 (algebraMap k F (c - Classical.choose hex)) := by
    have := val_sub_valuation_algebraic_properties_3 hC hs h
    convert this using 1
    simp [map_sub]
  rcases h2 with h2 | h2
  · apply kernel_nonzero
    have := (algebraMap k F).injective (h2.trans (map_zero _).symm)
    exact (sub_eq_zero.mp this).symm
  · rw [hC.trivial_on_base k F P _ (sub_ne_zero.mpr (Ne.symm kernel_nonzero))] at h2
    omega

theorem valuation_zero_at_zero_valuation_residue_field_approximation {P : valuation_subring_data_reduced_basis_valuation k F} {a : F} (h : P.upper_tail_sup 1 a) : P.val a = 0 :=
  val_one_eq hC (by simpa using h)

end Ord


section differential_operator_structure

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (hC : conjecture_bundle_reduced_basis_valuation)
  (hV : Val.entropy_admissibility) (X : Frame k K) {s : ℕ} (b : Fin s → k) (hb : tower_solution X b)
include hC

omit [alg_closed_char_zero_with_transcendental_ext k K] in
theorem valuation_neg_k_times_phi_in_R [alg_closed_char_zero_with_transcendental_ext k K] {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (y : valuation_subring_data_reduced_basis_valuation k K) :
    y.upper_tail_sup (-((w : ℤ) * X.K y)) φ := by
  have := (hC.valuation_ring_membership k K ((w : ℤ) • X.K + 0) φ).mp hφ y
  simpa using this

include hV hb

theorem vanishes_at_frame_element (w : ℕ) (y : valuation_subring_data_reduced_basis_valuation k K) (hy : y.upper_tail_sup 0 X.x) :
    y.upper_tail_sup ((w : ℤ) * X.K y) (minimal_poly_product X b ^ w) := by
  obtain ⟨-, -, -, -, add_order_eq_n⟩ := hV.index_indicator k K X s b hb
  have h1 : y.upper_tail_sup 1 (X.x - algebraMap k K (y.val X.x)) := hC.val_residue_approx k K y _ hy
  obtain ⟨-, -, hK, log_approx_bound, h_remainder_8⟩ := (add_order_eq_n y).2 _ h1
  by_cases hc : y.val X.x ∈ Set.range b
  · obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := hc
    have h_deriv_formula : minimal_poly_product X b = (X.x - algebraMap k K (b i0)) *
        ∏ i ∈ Finset.univ.erase i0, (X.x - algebraMap k K (b i)) :=
      (Finset.mul_prod_erase Finset.univ (fun i => X.x - algebraMap k K (b i))
        (Finset.mem_univ i0)).symm
    have hf : y.upper_tail_sup (X.K y + 1) (X.x - algebraMap k K (b i0)) := by
      right; rw [kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hK]; omega
    have hr : y.upper_tail_sup 0 (∏ i ∈ Finset.univ.erase i0, (X.x - algebraMap k K (b i))) := by
      apply valuation_product_closure hC
      intro i hi
      right
      rw [h_remainder_8 (b i) (fun h => (Finset.mem_erase.mp hi).1 (hb.inj (h.trans kernel_preservation_bounded_height_polynomials_and_eigenform_exi.symm)))]
    have hd : y.upper_tail_sup (X.K y + 1) (minimal_poly_product X b) := by
      rw [h_deriv_formula]; simpa using field_valuation_mul hC hf hr
    have hw : (0 : ℤ) ≤ (w : ℤ) := by positivity
    refine val_mono_valuation_algebraic_properties_3 (valuation_pow_multiple hC hd w) ?_
    nlinarith
  · have hd : y.upper_tail_sup 0 (minimal_poly_product X b) := by
      apply valuation_product_closure hC
      intro i _
      right
      rw [h_remainder_8 (b i) (fun h => hc ⟨i, h⟩)]
    rw [log_approx_bound hc]
    simpa using valuation_pow_multiple hC hd w

theorem rescale_domain (w : ℕ) {φ : K} (hφ : φ ∈ X.R w 0) (y : valuation_subring_data_reduced_basis_valuation k K) (hy : y.upper_tail_sup 0 X.x) :
    y.upper_tail_sup 0 (φ * minimal_poly_product X b ^ w) := by
  simpa using field_valuation_mul hC (valuation_neg_k_times_phi_in_R hC X hφ y) (vanishes_at_frame_element hC hV X b hb w y hy)

theorem valuation_phi_zero_when_c_not_in_range (w : ℕ) {φ : K} (hφ : φ ∈ X.R w 0) (y : valuation_subring_data_reduced_basis_valuation k K) {c : k}
    (hy : y.upper_tail_sup 1 (X.x - algebraMap k K c)) (hc : c ∉ Set.range b) : y.upper_tail_sup 0 φ := by
  obtain ⟨-, -, -, -, add_order_eq_n⟩ := hV.index_indicator k K X s b hb
  obtain ⟨-, -, -, log_approx_bound, -⟩ := (add_order_eq_n y).2 c hy
  simpa [log_approx_bound hc] using valuation_neg_k_times_phi_in_R hC X hφ y

end differential_operator_structure

section vanishing_at_points

variable {k K : Type} [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K] (hC : conjecture_bundle_reduced_basis_valuation)
  (hV : Val.entropy_admissibility) (X : Frame k K) {s : ℕ} (b : Fin s → k) (hb : tower_solution X b)
include hC hV hb

theorem chi_norm_sq_vanishes (N₀ N w : ℕ) (hN₀ : degree_2 X + s ≤ N₀) (hN : w * N₀ ^ 2 + N₀ ≤ N) {φ : K}
    (hφ : φ ∈ X.R w 0)
    (h0 : ∀ Q : valuation_subring_data_reduced_basis_valuation k K, frame_point_condition X b N Q → Q.val X.x ∉ Set.range b → Q.val φ = 0) :
    φ = 0 := by
  obtain ⟨pred_trace, hfd, -, -, add_order_eq_n⟩ := hV.index_indicator k K X s b hb
  have := hfd
  have : CharZero k := (‹alg_closed_char_zero_with_transcendental_ext k K›).char_zero_k
  have : CharZero k⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮X.x⟯).injective
  set ψ := φ * minimal_poly_product X b ^ w with hψ
  have pfaffian_as_determinant_of_submatrix := hb.two
  set i0 : Fin s := ⟨0, by omega⟩
  set choice_I2_lower_bound : Fin s := ⟨1, by omega⟩
  have hd : b choice_I2_lower_bound - b i0 ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := hb.inj h
    simp [i0, choice_I2_lower_bound, Fin.ext_iff] at this)
  set cc : ℕ → k := fun l => b i0 + (l : k) * (b choice_I2_lower_bound - b i0) with hcc
  have hinj : Function.Injective cc := by
    intro l l' h
    simp only [hcc, add_right_inj] at h
    exact_mod_cast mul_right_cancel₀ hd h
  have h_sqrt_nonneg_2 : ∀ i, 1 ≤ i → i ≤ degree_2 X → sqrt_eight_lambda_eta X (ψ ^ i) = 0 := by
    intro i hi1 norm_inv_two_i_complex_le_one
    obtain ⟨-, poly_x_pow_result⟩ := hV.polynomial_X_pow_times_renamed k K X s b hb w φ hφ i
    set L := (Finset.range (N + 1)).filter (fun l => cc l ∉ Set.range b) with hL
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun l : L => cc l.1) (fun l l' h => Subtype.ext (hinj h))
    · rintro ⟨l, hl⟩
      have hl' := Finset.mem_filter.mp hl
      have hreg : ∀ y : valuation_subring_data_reduced_basis_valuation k K, y.upper_tail_sup 0 X.x → y.upper_tail_sup 0 (ψ ^ i) := fun y hy => by
        simpa using valuation_pow_multiple hC (rescale_domain hC hV X b hb w hφ y hy) i
      rw [hV.poly_eval_formula k K X s b hb (ψ ^ i) hreg (cc l) hl'.2]
      apply finsum_eq_zero_of_forall_eq_zero
      intro y
      rw [finsum_eq_if]
      split_ifs with hy
      swap
      · rfl
      obtain ⟨hy0, hyv, -, -, -⟩ := (add_order_eq_n y).2 _ hy
      have h_intro_var_33 : frame_point_condition X b N y :=
        ⟨hy0, i0, choice_I2_lower_bound, l, Nat.lt_succ_iff.mp (Finset.mem_range.mp hl'.1), hyv⟩
      have cons_le_sum_pairs := h0 y h_intro_var_33 (by rw [hyv]; exact hl'.2)
      have hφ1 : y.upper_tail_sup 1 φ := by
        have := hC.val_residue_approx k K y φ (valuation_phi_zero_when_c_not_in_range hC hV X b hb w hφ y hy hl'.2)
        simpa [cons_le_sum_pairs] using this
      have h_deriv_formula := vanishes_at_frame_element hC hV X b hb w y hy0
      obtain ⟨-, -, -, log_approx_bound, -⟩ := (add_order_eq_n y).2 _ hy
      rw [log_approx_bound hl'.2, mul_zero] at h_deriv_formula
      have h_cont_diff_local_inverse : y.upper_tail_sup 1 ψ := by simpa using field_valuation_mul hC hφ1 h_deriv_formula
      apply valuation_zero_at_zero_valuation_residue_field_approximation hC
      refine val_mono_valuation_algebraic_properties_3 (valuation_pow_multiple hC h_cont_diff_local_inverse i) ?_
      omega
    · rw [Fintype.card_coe]
      have ht_result : ((Finset.range (N + 1)).filter (fun l => ¬ cc l ∉ Set.range b)).card ≤ s := by
        calc _ = (((Finset.range (N + 1)).filter (fun l => ¬ cc l ∉ Set.range b)).image cc).card :=
              (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (Finset.univ.image b).card := by
              apply Finset.card_le_card
              intro c hc
              obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
              obtain ⟨j, hj⟩ := not_not.mp (Finset.mem_filter.mp hl).2
              exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
          _ ≤ s := by simpa using Finset.card_image_le (s := Finset.univ) (f := b)
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := Finset.range (N + 1)) (fun l => cc l ∉ Set.range b)
      rw [Finset.card_range] at hsplit
      have hA : (s - 2) * w * i ≤ w * N₀ ^ 2 := by
        calc (s - 2) * w * i ≤ N₀ * w * N₀ :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
          _ = w * N₀ ^ 2 := by ring
      have := poly_x_pow_result
      rw [hL, hψ]
      generalize (s - 2) * w * i = A at *
      generalize w * N₀ ^ 2 = B at *
      omega
  have h_trace_eq_rank : ∀ i, 1 ≤ i → i ≤ finrank k⟮X.x⟯ K → Algebra.trace k⟮X.x⟯ K (ψ ^ i) = 0 := by
    intro i h1 h2
    obtain ⟨hIs, -⟩ := hV.polynomial_X_pow_times_renamed k K X s b hb w φ hφ i
    have aeval_gen_sqrt_eta : aeval (AdjoinSimple.gen k X.x) (sqrt_eight_lambda_eta X (ψ ^ i)) =
        Algebra.trace k⟮X.x⟯ K (ψ ^ i) := hIs
    rw [← aeval_gen_sqrt_eta, h_sqrt_nonneg_2 i h1 h2, map_zero]
  obtain ⟨e, he0, hrec, hsum⟩ := hV.power_sum_newton_identity k⟮X.x⟯ K ψ
  have he : ∀ j, 1 ≤ j → j ≤ finrank k⟮X.x⟯ K → e j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro h1 h2
      have hr := hrec j
      have hs0 : ∑ i ∈ Finset.range j, e i * Algebra.trace k⟮X.x⟯ K (ψ ^ (j - i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have := Finset.mem_range.mp hi
        rw [h_trace_eq_rank (j - i) (by omega) (by omega), mul_zero]
      rw [hs0, neg_zero] at hr
      rcases mul_eq_zero.mp hr with h | h
      · exact absurd h (Nat.cast_ne_zero.mpr (by omega))
      · exact h
  rw [Finset.sum_range_succ'] at hsum
  rw [Finset.sum_eq_zero (fun j hj => by
    rw [he (j + 1) (by omega) (by have := Finset.mem_range.mp hj; omega), zero_smul])] at hsum
  rw [zero_add, he0, one_smul, Nat.sub_zero] at hsum
  have psi_zero_eq : ψ = 0 := eq_zero_of_pow_eq_zero hsum
  rw [hψ] at psi_zero_eq
  rcases mul_eq_zero.mp psi_zero_eq with h | h
  · exact h
  · exfalso
    have h' := eq_zero_of_pow_eq_zero h
    simp only [minimal_poly_product] at h'
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h'
    apply pred_trace
    rw [sub_eq_zero.mp hi]
    exact isAlgebraic_algebraMap _

end vanishing_at_points

end reduction_valuation_ring_properties

theorem reduction_valuation_ring_properties : theorem_type_1_lattice_reduction_implies_bounded := by
  intro hC hV N₀ N w K _ _ _ X s b hb hN₀ hN hw
  obtain ⟨-, -, -, hfin, add_order_eq_n⟩ := hV.index_indicator dual_algebraic_closure_Q K X s b hb
  refine ⟨?_, ?_⟩
  · have hsub : {Q | frame_point_condition X b N Q} ⊆ ⋃ (i : Fin s) (j : Fin s) (l : Fin (N + 1)),
        {y : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K |
          y.upper_tail_sup 1 (X.x - algebraMap dual_algebraic_closure_Q K (b i + ((l : ℕ) : dual_algebraic_closure_Q) * (b j - b i)))} := by
      rintro Q ⟨h_log_height_nonneg_2, i, j, l, hl, frame_derivative_formula⟩
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨i, j, ⟨l, by omega⟩, ?_⟩
      have := hC.val_residue_approx dual_algebraic_closure_Q K Q X.x h_log_height_nonneg_2
      rw [frame_derivative_formula] at this
      exact this
    exact (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
      Set.finite_iUnion fun l => hfin _).subset hsub
  · intro r f hli hf
    let G := {Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K | frame_point_condition X b N Q ∧ Q.val X.x ∉ Set.range b}
    let v : G → (Fin r → dual_algebraic_closure_Q) := fun Q i => Q.1.val (f i)
    have h_deformation : Submodule.span dual_algebraic_closure_Q (Set.range v) = ⊤ := by
      by_contra kernel_nonzero
      obtain ⟨ℓ, hℓ, is_unit_preserved_under_ring_map⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
        (lt_top_iff_ne_top.mpr kernel_nonzero) inferInstance
      let c : Fin r → dual_algebraic_closure_Q := fun i => ℓ fun j => if i = j then 1 else 0
      have h_mem_prime_factors : ∀ u, ℓ u = ∑ i, u i * c i := fun u => by
        rw [LinearMap.pi_apply_eq_sum_univ ℓ u]; rfl
      have hc : c ≠ 0 := by
        intro hc0
        apply hℓ
        refine LinearMap.ext fun u => ?_
        rw [h_mem_prime_factors u]
        simp [hc0]
      have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ Q : G, ∑ i, Q.1.val (f i) * c i = 0 := by
        intro Q
        have hmem : ℓ (v Q) ∈ (Submodule.span dual_algebraic_closure_Q (Set.range v)).map ℓ :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨Q, rfl⟩)
        rw [is_unit_preserved_under_ring_map, Submodule.mem_bot, h_mem_prime_factors] at hmem
        exact hmem
      set φ : K := ∑ i, c i • f i with phi_def
      have hφ : φ ∈ X.R w 0 := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)
      have complex_sign_to_zmod2 : ∀ Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, frame_point_condition X b N Q → Q.val X.x ∉ Set.range b → Q.val φ = 0 := by
        intro Q hQ hQb
        have h1 : Q.upper_tail_sup 1 (X.x - algebraMap dual_algebraic_closure_Q K (Q.val X.x)) := hC.val_residue_approx dual_algebraic_closure_Q K Q X.x hQ.1
        have hsum : Q.upper_tail_sup 1 (φ - algebraMap dual_algebraic_closure_Q K (∑ i, c i * Q.val (f i))) := by
          have heq : φ - algebraMap dual_algebraic_closure_Q K (∑ i, c i * Q.val (f i)) =
              ∑ i, algebraMap dual_algebraic_closure_Q K (c i) * (f i - algebraMap dual_algebraic_closure_Q K (Q.val (f i))) := by
            simp [phi_def, Algebra.smul_def, map_sum, mul_sub, Finset.sum_sub_distrib]
          rw [heq]
          apply reduction_valuation_ring_properties.valuation_sum_of_each_ge hC
          intro i _
          have := reduction_valuation_ring_properties.field_valuation_mul hC (reduction_valuation_ring_properties.zero_algebraMap hC Q (c i))
            (hC.val_residue_approx dual_algebraic_closure_Q K Q (f i) (reduction_valuation_ring_properties.valuation_phi_zero_when_c_not_in_range hC hV X b hb w (hf i) Q h1 hQb))
          simpa using this
        rw [reduction_valuation_ring_properties.val_one_eq hC hsum]
        have := house_zero_eq_zero_house_function_and_theta_polynomials ⟨Q, hQ, hQb⟩
        simpa [mul_comm] using this
      have phi_bound := reduction_valuation_ring_properties.chi_norm_sq_vanishes hC hV X b hb N₀ N w hN₀ hN hφ complex_sign_to_zmod2
      exact hc (funext (Fintype.linearIndependent_iff.mp hli c phi_bound))
    obtain ⟨B, bound_witness_2, h_bound_18, lin_indep_b⟩ := exists_linearIndependent dual_algebraic_closure_Q (Set.range v)
    let β := Basis.mk lin_indep_b (by rw [Subtype.range_coe, h_bound_18, h_deformation])
    let e : B ≃ Fin r := β.indexEquiv (Pi.basisFun dual_algebraic_closure_Q (Fin r))
    have hQ : ∀ j : Fin r, ∃ Q : G, v Q = (e.symm j).1 := fun j => bound_witness_2 (e.symm j).2
    choose Q h_q_exists_8 using hQ
    refine ⟨fun j => (Q j).1, fun j => (Q j).2, ?_⟩
    have hcols : LinearIndependent dual_algebraic_closure_Q (Matrix.of fun i j => (Q j).1.val (f i)).col := by
      have : (Matrix.of fun i j => (Q j).1.val (f i)).col =
          fun j => ((e.symm j) : Fin r → dual_algebraic_closure_Q) := by
        funext j i
        rw [← h_q_exists_8 j]
        rfl
      rw [this]
      exact lin_indep_b.comp _ e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
