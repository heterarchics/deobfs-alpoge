import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace shifted_derivation_valuation

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def shift (a : Derivation ℤ F F) (X : Frame Ω F) (θ : F) : Derivation ℤ F F :=
  a - θ • X.D.restrictScalars ℤ

theorem shift_coeff_2 (a : Derivation ℤ F F) (X : Frame Ω F) (θ f : F) :
    shift a X θ f = a f - θ * X.D f := by
  simp [shift]

def edge_point (X : Frame Ω F) (e : F) : Derivation ℤ F F := e • X.D.restrictScalars ℤ

theorem scaled_frame_derivation_apply (X : Frame Ω F) (e f : F) : edge_point X e f = e * X.D f := by
  simp [edge_point]

theorem scaled_frame_derivation_vanishes_on_base (X : Frame Ω F) (e : F) (c : Ω) : edge_point X e (algebraMap Ω F c) = 0 := by
  simp [scaled_frame_derivation_apply]

theorem shift_preserves_base_map (a : Derivation ℤ F F) (X : Frame Ω F) (θ : F) (c : Ω) :
    shift a X θ (algebraMap Ω F c) = a (algebraMap Ω F c) := by
  simp [shift_coeff_2]

theorem shift_self_zero (a : Derivation ℤ F F) (X : Frame Ω F) {p : F} (hp : X.D p ≠ 0) :
    shift a X (a p / X.D p) p = 0 := by
  rw [shift_coeff_2, div_mul_cancel₀ _ hp, sub_self]

theorem shift_valuation_bound_on_base {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F} (hl : good_element_condition_growth_sequence_moments d a) {b : Valuation Ω ℝ≥0}
    (hd : ∀ c, b (d c) ≤ b c) {w : Valuation F ℝ≥0} (hw : ∀ c, w (algebraMap Ω F c) = b c) (X : Frame Ω F)
    (θ : F) (c : Ω) : w (shift a X θ (algebraMap Ω F c)) ≤ b c := by
  rw [shift_preserves_base_map, hl c, hw]
  exact hd c

theorem scaled_derivation_valuation_bound_on_base {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} (X : Frame Ω F) (e : F) (c : Ω) :
    w (edge_point X e (algebraMap Ω F c)) ≤ b c := by
  rw [scaled_frame_derivation_vanishes_on_base, map_zero]
  exact zero_le

theorem derivation_valuation_product_rule {b : Valuation Ω ℝ≥0} {w : Valuation F ℝ≥0} (hw : ∀ c, w (algebraMap Ω F c) = b c)
    {p q : F} {c : Ω} (hc0 : c ≠ 0) (hpq : p * q = algebraMap Ω F c) (δ : Derivation ℤ F F)
    (hc : w (δ (algebraMap Ω F c)) ≤ b c) (hp : w (δ p) ≤ w p) : w (δ q) ≤ w q := by
  have h0 : p * q ≠ 0 := by rw [hpq]; exact (map_ne_zero _).2 hc0
  have e : p * δ q = δ (algebraMap Ω F c) - q * δ p := by
    rw [← hpq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have h1 : w p * w (δ q) ≤ w p * w q := by
    rw [← map_mul, e]
    refine (Valuation.map_sub _ _ _).trans (max_le (hc.trans ?_) ?_)
    · rw [← hw, ← hpq, map_mul]
    · rw [map_mul, mul_comm (w p)]
      exact mul_le_mul_right hp _
  exact le_of_mul_le_mul_left h1 (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (left_ne_zero_of_mul h0)))

theorem unit_not_in_image {K : Type} [Field K] [Algebra L K] [alg_closed_char_zero_with_transcendental_ext L K] (hC : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation L K) {g : K}
    (h : P.to_fin_conversion g = 1) (c : L) : g ≠ algebraMap L K c := by
  rintro rfl
  by_cases hc : c = 0
  · rw [hc, map_zero, P.valuation_alt_zero_maps_to_zero] at h
    exact absurd h (by norm_num)
  · rw [hC.trivial_on_base L K P c hc] at h
    exact absurd h (by norm_num)

theorem par_inverse_relation {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} {b : Valuation Ω ℝ≥0} (hM : good_model b M) {β : S.dependent_pair_type}
    (hn : β ∈ S.count_in_N) : ∃ c : Ω, M.par β ≠ 0 ∧ (M.par β)⁻¹ = M.par (S.H_dominates_image β) * algebraMap Ω F c := by
  obtain ⟨c, hc0, -, hpq⟩ := (hM.par β).2.2 hn
  have h0 : M.par β * M.par (S.H_dominates_image β) ≠ 0 := by rw [hpq]; exact (map_ne_zero _).2 hc0
  refine ⟨c⁻¹, left_ne_zero_of_mul h0, ?_⟩
  rw [map_inv₀, ← hpq, mul_inv, ← mul_assoc, mul_comm (M.par (S.H_dominates_image β)), mul_assoc,
    mul_inv_cancel₀ (right_ne_zero_of_mul h0), mul_one]

omit [Algebra L Ω] in
theorem derivation_quotient_well_defined_derivation_quotient_extension {S : galois_frame_structure L} (M : reduction_problem_data Ω F S) (X : Frame Ω F) (a : Derivation ℤ F F) (β : S.dependent_pair_type)
    (hD : X.D (M.par β) ≠ 0) (θ : F) :
    (a (M.par β) / X.D (M.par β) - θ) / M.gen X β =
      shift a X θ (M.par β) / (if β ∈ S.count_in_N then M.par β else 1) := by
  rw [reduction_problem_data.gen, shift_coeff_2, div_div_eq_mul_div, sub_mul, div_mul_cancel₀ _ hD]

variable [alg_closed_char_zero_with_transcendental_ext Ω F] {t : Ω}

theorem derivation_preserves_ideal_membership (hC : conjecture_bundle_reduced_basis_valuation) (y : valuation_subring_data_reduced_basis_valuation Ω F) {z : F} (hz : y.to_fin_conversion z = 1) (δ : Derivation ℤ F F)
    (e : Derivation ℤ Ω Ω) (he : ∀ c, δ (algebraMap Ω F c) = algebraMap Ω F (e c)) (h : y.upper_tail_sup 0 (δ z))
    {o : F} (ho : y.upper_tail_sup 0 o) : y.upper_tail_sup 0 (δ o) := by
  have hk := (hC.h_derivation_coeff_formula Ω F y z δ e hz he).1.2 ((hC.valuation_ring_char Ω F y _).2 h)
  exact (hC.valuation_ring_char Ω F y _).1 (hk o ((hC.valuation_ring_char Ω F y o).2 ho))

theorem dual_base_change (k : main_prop_structure) (hB : transcendental_extension_setup L t) (X : Frame Ω F) (b : ring_hom_data L t) {S : galois_frame_structure L} {M : reduction_problem_data Ω F S}
    (hM : good_model b.1 M) (β : S.dependent_pair_type) (δ : Derivation ℤ F F) (hc : ∀ c, M.v β.1 (δ (algebraMap Ω F c)) ≤ b.1 c)
    (hp : M.v β.1 (δ (M.par β)) ≤ 1) (g : F) : M.v β.1 (δ g) ≤ M.v β.1 g := by
  have hG := ((k.model.vertex L Ω F t hB X b S M hM β.1).1 (M.par β) (hM.par β).1.2.1
    (fun c => unit_not_in_image k.def_X β.2 (hM.par β).2.1 c)).1
  exact (k.val_ev_dominated_by_const L Ω F t hB b (M.v β.1) (M.par β) hG).2.1 δ hc hp g

theorem valuation_derivation_bound_shifted_derivation_valuation (k : main_prop_structure) (hB : transcendental_extension_setup L t) (X : Frame Ω F) (b : ring_hom_data L t) {S : galois_frame_structure L}
    {M : reduction_problem_data Ω F S} (hM : good_model b.1 M) (β : S.dependent_pair_type) (δ : Derivation ℤ F F)
    (hc : ∀ i c, M.v i (δ (algebraMap Ω F c)) ≤ b.1 c) (h1 : M.v β.1 (δ (M.par β)) ≤ 1)
    (h2 : β ∈ S.count_in_N → M.v (S.H_dominates_image β).1 (δ (M.par β)) ≤ M.v (S.H_dominates_image β).1 (M.par β)) {o : F}
    (ho : o ∈ M.computable_with_exp_bound β) : M.v β.1 (δ o) ≤ 1 ∧ M.v (S.H_dominates_image β).1 (δ o) ≤ 1 := by
  refine ⟨(dual_base_change k hB X b hM β δ (hc _) h1 o).trans ho.2.1, ?_⟩
  by_cases hn : β ∈ S.count_in_N
  · obtain ⟨c, hc0, -, hpq⟩ := (hM.par β).2.2 hn
    have hq : M.v (S.H_dominates_image β).1 (δ (M.par (S.H_dominates_image β))) ≤ 1 :=
      (derivation_valuation_product_rule (hM.ext _) hc0 hpq δ (hc _ c) (h2 hn)).trans (hM.par (S.H_dominates_image β)).1.2.1
    exact (dual_base_change k hB X b hM (S.H_dominates_image β) δ (hc _) hq o).trans ho.2.2
  · have e : S.H_dominates_image β = β := S.not_mem_ramification_iff_fixed.1 hn
    rw [e]
    exact (dual_base_change k hB X b hM β δ (hc _) h1 o).trans ho.2.1

theorem residual_norm_eq_one (k : main_prop_structure) (hB : transcendental_extension_setup L t) (X : Frame Ω F) (b : ring_hom_data L t) {S : galois_frame_structure L}
    {M : reduction_problem_data Ω F S} (hM : good_model b.1 M) (β : S.dependent_pair_type) {x : valuation_subring_data_reduced_basis_valuation Ω F} (hx : M.Over x β) :
    x.to_fin_conversion (M.par β - algebraMap Ω F (x.val (M.par β))) = 1 :=
  ((k.model.coord L Ω F t hB X b S M hM β).1 x hx).2

theorem par_nonzero_shifted_derivation_valuation (k : main_prop_structure) (hB : transcendental_extension_setup L t) (X : Frame Ω F) (b : ring_hom_data L t) {S : galois_frame_structure L}
    {M : reduction_problem_data Ω F S} (hM : good_model b.1 M) (β : S.dependent_pair_type) : X.D (M.par β) ≠ 0 := by
  obtain ⟨x, hx⟩ := (k.int_valuation hB X hM).is_match_at β
  have h := X.frame_derivative_nonzero_at_root_reduced_basis_valuation k.def_X.trivial_on_base k.def_X.exists_derivation_unit k.def_X.derivation_scaling_value x
    (residual_norm_eq_one k hB X b hM β hx)
  simpa using h

theorem shift_valuation_bound (k : main_prop_structure) (hB : transcendental_extension_setup L t) (X : Frame Ω F) (b : ring_hom_data L t) {S : galois_frame_structure L}
    {M : reduction_problem_data Ω F S} (hM : good_model b.1 M) (a : Derivation ℤ F F) :
    ∃ f, ∀ i, M.v i (shift a X f (M.z i)) ≤ 1 := by
  have hz : ∀ i, X.D (M.z i) ≠ 0 := fun i => (k.model.vertex L Ω F t hB X b S M hM i).2.2
  have hw : ∀ i, M.v i (X.D (M.z i)) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hz i)
  have := S.pos
  let s : ℝ≥0 := Finset.univ.inf' Finset.univ_nonempty fun i => (M.v i (X.D (M.z i)))⁻¹
  have hs : 0 < s := (Finset.lt_inf'_iff _).2 fun i _ => inv_pos.2 (zero_lt_iff.2 (hw i))
  have hM' := k.int_valuation hB X hM
  obtain ⟨f, hf⟩ := k.approx L Ω F b.1 (k.implies_scheme_height_bounds_3 hB b) S.ι M.v hM.inj (fun i => ⟨hM.ext i, hM'.group i⟩)
    (fun i => a (M.z i) / X.D (M.z i)) s hs
  refine ⟨f, fun i => ?_⟩
  have e : shift a X f (M.z i) = X.D (M.z i) * (a (M.z i) / X.D (M.z i) - f) := by
    rw [shift_coeff_2, mul_sub, mul_div_cancel₀ _ (hz i)]
    ring
  rw [e, map_mul, Valuation.map_sub_swap]
  calc M.v i (X.D (M.z i)) * M.v i (f - a (M.z i) / X.D (M.z i))
      ≤ M.v i (X.D (M.z i)) * s := mul_le_mul_right (hf i).le _
    _ ≤ M.v i (X.D (M.z i)) * (M.v i (X.D (M.z i)))⁻¹ :=
      mul_le_mul_right (Finset.inf'_le _ (Finset.mem_univ i)) _
    _ = 1 := mul_inv_cancel₀ (hw i)

end shifted_derivation_valuation

open shifted_derivation_valuation in
theorem galois_stable_factorization_proved : main_implication_8_extended_scheme_cofinal_bounds := by
  intro k _ L Ω F _ _ _ _ _ _ t hB X b S M hM d a hl hd
  have h_approx_cond_2 : ∀ θ i c, M.v i (shift a X θ (algebraMap Ω F c)) ≤ b.1 c :=
    fun θ i c => shift_valuation_bound_on_base hl hd (hM.ext i) X θ c
  have implies_hecke_eigenvec_and_sl2_triple_3 : ∀ e i c, M.v i (edge_point X e (algebraMap Ω F c)) ≤ b.1 c := fun e i c => scaled_derivation_valuation_bound_on_base X e c
  have hD : ∀ β, X.D (M.par β) ≠ 0 := par_nonzero_shifted_derivation_valuation k hB X b hM
  refine ⟨?_, fun β => ⟨?_, ?_⟩⟩
  · obtain ⟨f, hf⟩ := shift_valuation_bound k hB X b hM a
    have key : ∀ i g, M.v i (shift a X f g) ≤ M.v i g := fun i g =>
      (k.val_ev_dominated_by_const L Ω F t hB b (M.v i) (M.z i) (k.model.vertex L Ω F t hB X b S M hM i).2.1).2.1 _
        (h_approx_cond_2 f i) (hf i) g
    refine ⟨f, fun β => ?_⟩
    rw [derivation_quotient_well_defined_derivation_quotient_extension M X a β (hD β)]
    have fin : ∀ i, M.v i (M.par β) ≤ 1 →
        M.v i (shift a X f (M.par β) / (if β ∈ S.count_in_N then M.par β else 1)) ≤ 1 := by
      intro i hi
      split_ifs with hn
      · obtain ⟨c, hp0, -⟩ := par_inverse_relation hM hn
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hp0))).2 (key i _)
      · rw [div_one]
        exact (key i _).trans hi
    exact ⟨fin _ (hM.par β).1.2.1, fin _ (hM.par β).1.2.2⟩
  · intro y hy
    have hz : y.to_fin_conversion y.frame_K_of_other_place = 1 := y.valuation_uniformizer_val k.def_X.h_val_surjective
    have hDz : X.D y.frame_K_of_other_place ≠ 0 :=
      X.frame_derivative_nonzero_at_root_reduced_basis_valuation k.def_X.trivial_on_base k.def_X.exists_derivation_unit k.def_X.derivation_scaling_value y hz
    have hk : y.upper_tail_sup 0 (shift a X (a y.frame_K_of_other_place / X.D y.frame_K_of_other_place) (M.par β)) :=
      derivation_preserves_ideal_membership k.def_X y hz _ d (fun c => by rw [shift_preserves_base_map, hl])
        (by rw [shift_self_zero a X hDz]; exact y.zero_base_valuation_arithmetic_laurent_series 0) ((hM.par β).1.1 y hy)
    rw [← neg_sub, neg_div, derivation_quotient_well_defined_derivation_quotient_extension M X a β (hD β)]
    apply y.val_neg_valuation_algebraic_properties_3 k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio
    split_ifs with hn
    · obtain ⟨c, -, hinv⟩ := par_inverse_relation hM hn
      have hq : y.upper_tail_sup 0 (M.par (S.H_dominates_image β)) := (hM.par (S.H_dominates_image β)).1.1 y (M.over_iff_conjugation_over.2 hy)
      rw [div_eq_mul_inv, hinv]
      simpa only [add_zero] using
        y.field_valuation_mul k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio hk (y.field_valuation_mul k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio hq (y.zero_algebraMap k.def_X.trivial_on_base c))
    · rwa [div_one]
  · intro o ho
    have h_prime_2 := hD β
    have intertwining_structured_decomposition_partition_3 : ∀ (δ : Derivation ℤ F F) (e : Derivation ℤ Ω Ω),
        (∀ c, δ (algebraMap Ω F c) = algebraMap Ω F (e c)) →
        (∀ x, M.Over x β → x.upper_tail_sup 0 (δ (M.par β))) → ∀ x, M.Over x β → x.upper_tail_sup 0 (δ o) := by
      intro δ e he h x hx
      refine derivation_preserves_ideal_membership k.def_X x (residual_norm_eq_one k hB X b hM β hx) δ e he ?_ (ho.1 x hx)
      rw [map_sub, he]
      exact x.val_sub_valuation_algebraic_properties_3 k.def_X.valuation_log_index_multiplicative_height_valuation_decompositio k.def_X.multiplicative_to_additive_valuation (h x hx) (x.zero_algebraMap k.def_X.trivial_on_base _)
    have hg : edge_point X (M.gen X β) (M.par β) = if β ∈ S.count_in_N then M.par β else 1 := by
      rw [scaled_frame_derivation_apply, reduction_problem_data.gen, div_mul_cancel₀ _ h_prime_2]
    rw [← shift_coeff_2, ← scaled_frame_derivation_apply]
    refine ⟨⟨intertwining_structured_decomposition_partition_3 _ d (fun c => by rw [shift_preserves_base_map, hl])
        (fun x _ => by rw [shift_self_zero a X h_prime_2]; exact x.zero_base_valuation_arithmetic_laurent_series 0),
      valuation_derivation_bound_shifted_derivation_valuation k hB X b hM β _ (h_approx_cond_2 _) (by rw [shift_self_zero a X h_prime_2, map_zero]; exact zero_le_one)
        (fun _ => by rw [shift_self_zero a X h_prime_2, map_zero]; exact zero_le) ho⟩,
      ⟨intertwining_structured_decomposition_partition_3 _ 0 (fun c => by rw [scaled_frame_derivation_vanishes_on_base]; simp) (fun x hx => ?_),
      valuation_derivation_bound_shifted_derivation_valuation k hB X b hM β _ (implies_hecke_eigenvec_and_sl2_triple_3 _) ?_ (fun hn => by rw [hg]; simp [hn]) ho⟩⟩
    · rw [hg]
      split_ifs
      · exact (hM.par β).1.1 x hx
      · simpa using x.zero_algebraMap k.def_X.trivial_on_base (1 : Ω)
    · rw [hg]
      split_ifs
      · exact (hM.par β).1.2.1
      · simp

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
