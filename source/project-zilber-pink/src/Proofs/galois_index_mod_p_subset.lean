module
public import Proofs.theta_element_zmod_lift
public import Proofs.field_sieve_parametric
public import Proofs.reduction_mod_prime_power
public import Proofs.field_encoding_injectivity
public import Proofs.shifted_sum_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

namespace main_construction_data_additive_combinatorics_sieve
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)

def element_from_galois_index (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') : 𝓞 L := ∑ c, (((j c : ℕ) + 1 : ℕ) : ℤ) • w.ext_galois_basis β c

def lipschitz_selection_map (β : L ≃ₐ[ℚ] L) {H' : ℕ} (θ : Bool × (w.D → Fin H')) : Bool × 𝓞 L := (θ.1, w.element_from_galois_index β θ.2)

def false_paired_element_from_galois (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') : Bool × 𝓞 L := (false, w.element_from_galois_index β j)

end main_construction_data_additive_combinatorics_sieve

namespace main_construction_data_additive_combinatorics_sieve.bounded_ideal_data
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {Y : ℕ} {ζ : ℝ}
  (T : w.bounded_ideal_data ω Y ζ)

def def_pair_with_shifted_element (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) {H' : ℕ} (j : w.D → Fin H') : Bool × 𝓞 L := (true, w.element_from_galois_index β j + T.u P)

def def_image_set_mod_p (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' : ℕ) : Finset (ZMod P) :=
  Finset.univ.image fun θ : Bool × (w.D → Fin H') => ((T.fiber_set_bounded_dependence_structure P n (w.lipschitz_selection_map β θ) : ℤ) : ZMod P)

theorem exists_disjoint_subset_mod_p (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ)
    (h : (T.def_image_set_mod_p β P n H').card + k ≤ (P : ℕ)) :
    ∃ N' : Finset (ZMod P), N'.card = k ∧ Disjoint N' (T.def_image_set_mod_p β P n H') := by
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have hc : k ≤ (Finset.univ \ T.def_image_set_mod_p β P n H').card := by
    rw [Finset.card_univ_diff, ZMod.card]
    omega
  obtain ⟨N', h_n'_card, h_coeff_bind⟩ := Finset.exists_subset_card_eq hc
  exact ⟨N', h_coeff_bind, Finset.disjoint_left.2 fun x hx hm => (Finset.mem_sdiff.1 (h_n'_card hx)).2 hm⟩

open Classical in
def def_complement_subset_mod_p (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ) : Finset (ZMod P) :=
  if h : (T.def_image_set_mod_p β P n H').card + k ≤ (P : ℕ) then (T.exists_disjoint_subset_mod_p β P n H' k h).choose else ∅

theorem card_image_set_bound (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' : ℕ) :
    (T.def_image_set_mod_p β P n H').card ≤ 2 * H' ^ Fintype.card w.D := by
  unfold def_image_set_mod_p
  refine Finset.card_image_le.trans ?_
  simp

theorem complement_avoids_image (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ)
    (h : 2 * H' ^ Fintype.card w.D + k ≤ (P : ℕ)) :
    (T.def_complement_subset_mod_p β P n H' k).card = k ∧
      ∀ θ : Bool × (w.D → Fin H'), ((T.fiber_set_bounded_dependence_structure P n (w.lipschitz_selection_map β θ) : ℤ) : ZMod P) ∉ T.def_complement_subset_mod_p β P n H' k := by
  have h' : (T.def_image_set_mod_p β P n H').card + k ≤ (P : ℕ) := by
    have := T.card_image_set_bound β P n H'
    omega
  have hoff : T.def_complement_subset_mod_p β P n H' k = (T.exists_disjoint_subset_mod_p β P n H' k h').choose := by
    unfold def_complement_subset_mod_p
    rw [dif_pos h']
  obtain ⟨h1, h2⟩ := (T.exists_disjoint_subset_mod_p β P n H' k h').choose_spec
  refine ⟨by rw [hoff]; exact h1, fun θ hθ => ?_⟩
  rw [hoff] at hθ
  have hm : ((T.fiber_set_bounded_dependence_structure P n (w.lipschitz_selection_map β θ) : ℤ) : ZMod P) ∈ T.def_image_set_mod_p β P n H' := by
    unfold def_image_set_mod_p
    exact Finset.mem_image.2 ⟨θ, Finset.mem_univ _, rfl⟩
  exact Finset.disjoint_left.1 h2 hθ hm

theorem expectation_symmetrization_bound (β : L ≃ₐ[ℚ] L) {S : ℝ} {P : Nat.Primes} (hIn : w.monotone_predicate_le ω) (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc : w.supported_by_K_only ^ 10 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) (h_apply_11 : 1 ≤ w.floor_scaled_power_field_sieve_construction Y S) (f : Bool × 𝓞 L → ℝ) (C : ℝ)
    (hf : ∀ l, |f l| ≤ C) :
    𝔼 θ : Bool × (w.D → Fin (w.floor_scaled_power_field_sieve_construction Y S)), f (w.lipschitz_selection_map β θ) ≤
      𝔼 j : w.D → Fin (w.floor_scaled_power_field_sieve_construction Y S), (f (w.false_paired_element_from_galois β j) + f (T.def_pair_with_shifted_element β P j)) / 2 + C * w.normalized_cardinality_ratio Y S := by
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.2 (w.ext_galois_basis β).index_nonempty
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf (true, 0))
  have hc0 : 0 ≤ w.supported_by_K_only := by linarith [w.entropy_admissible.hundred]
  have hr0 : 0 ≤ w.root_threshold Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold main_construction_data_additive_combinatorics_sieve.normalized_cardinality_ratio
  set H' := w.floor_scaled_power_field_sieve_construction Y S with h_prime_eq_c2_t
  have h_prime_ge_one : (1 : ℝ) ≤ H' := by exact_mod_cast h_apply_11
  have height_pos_x : (0 : ℝ) < H' := by linarith
  set t : w.D → ℤ := fun c => (w.ext_galois_basis β).repr (T.u P) c with ht
  set g : (w.D → ℤ) → ℝ := fun x => f (true, ∑ c, (x c + 1) • w.ext_galois_basis β c) with hg
  have e1 : ∀ j : w.D → Fin H', f (true, w.element_from_galois_index β j) = g (fun c => (j c : ℤ)) := by
    intro j
    simp only [hg, main_construction_data_additive_combinatorics_sieve.element_from_galois_index]
    congr 2
  have e2 : ∀ j : w.D → Fin H', f (T.def_pair_with_shifted_element β P j) = g (fun c => (j c : ℤ) + t c) := by
    intro j
    simp only [hg, main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.def_pair_with_shifted_element, main_construction_data_additive_combinatorics_sieve.element_from_galois_index]
    congr 2
    conv_lhs => rw [← (w.ext_galois_basis β).sum_repr (T.u P)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← add_smul]
    congr 1
    simp only [ht]
    push_cast
    ring
  have height_product_bound_height_invariance_and_dependence := shift_sum_bounds.general_shift_sum_bound H' g (fun x => hf _) t
  have hT : ∑ c, |(t c : ℝ)| ≤ Fintype.card w.D * (w.supported_by_K_only * (S⁻¹ ^ 300 * w.root_threshold Y)) := by
    have hu := T.house_bound_4 P hP
    have hzr : ζ * w.root_threshold Y ≤ S⁻¹ ^ 300 * w.root_threshold Y := mul_le_mul_of_nonneg_right hζ hr0
    calc ∑ c, |(t c : ℝ)| ≤ ∑ _c : w.D, w.supported_by_K_only * (S⁻¹ ^ 300 * w.root_threshold Y) := by
          apply Finset.sum_le_sum
          intro c _
          exact ((w.entropy_admissible.house β (T.u P)).1 c).trans (mul_le_mul_of_nonneg_left (hu.trans hzr) hc0)
      _ = _ := by simp
  have hL : 𝔼 θ : Bool × (w.D → Fin H'), f (w.lipschitz_selection_map β θ) =
      (∑ j : w.D → Fin H', g (fun c => (j c : ℤ)) + ∑ j : w.D → Fin H', f (w.false_paired_element_from_galois β j)) /
        (2 * (H' : ℝ) ^ Fintype.card w.D) := by
    rw [Finset.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [main_construction_data_additive_combinatorics_sieve.lipschitz_selection_map, main_construction_data_additive_combinatorics_sieve.false_paired_element_from_galois, e1, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hR : 𝔼 j : w.D → Fin H', (f (w.false_paired_element_from_galois β j) + f (T.def_pair_with_shifted_element β P j)) / 2 =
      (∑ j : w.D → Fin H', f (w.false_paired_element_from_galois β j) + ∑ j : w.D → Fin H', g (fun c => (j c : ℤ) + t c)) /
        (2 * (H' : ℝ) ^ Fintype.card w.D) := by
    rw [Finset.expect_eq_sum_div_card, ← Finset.sum_div, Finset.sum_add_distrib]
    simp only [e2, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  rw [hL, hR]
  set A := ∑ j : w.D → Fin H', f (w.false_paired_element_from_galois β j)
  set B := ∑ j : w.D → Fin H', g (fun c => (j c : ℤ))
  set B' := ∑ j : w.D → Fin H', g (fun c => (j c : ℤ) + t c)
  set M := (H' : ℝ) ^ (Fintype.card w.D - 1)
  set linear_combination_map_modular_lift_approximations := ∑ c, |(t c : ℝ)|
  have hN : (H' : ℝ) ^ Fintype.card w.D = H' * M := by
    rw [← pow_succ']
    congr 1
    omega
  have hM : 0 < M := by positivity
  have habs : B - B' ≤ 2 * C * linear_combination_map_modular_lift_approximations * M := (le_abs_self _).trans height_product_bound_height_invariance_and_dependence
  rw [hN]
  have key : (B + A) / (2 * (H' * M)) - (A + B') / (2 * (H' * M)) = (B - B') / (2 * (H' * M)) := by ring
  have matrix_left_inverse : (B - B') / (2 * (H' * M)) ≤ C * linear_combination_map_modular_lift_approximations / H' := by
    rw [div_le_div_iff₀ (by positivity) height_pos_x]
    have := mul_le_mul_of_nonneg_right habs height_pos_x.le
    nlinarith
  have unit_shift_lemma : C * linear_combination_map_modular_lift_approximations / H' ≤ C * ((Fintype.card w.D : ℝ) * w.supported_by_K_only * S⁻¹ ^ 300 * w.root_threshold Y / H') := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    apply div_le_div_of_nonneg_right _ height_pos_x.le
    linarith [hT]
  linarith

private theorem repr_of (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (c : w.D) :
    (w.ext_galois_basis β).repr (w.element_from_galois_index β j) c = (((j c : ℕ) + 1 : ℕ) : ℤ) := by
  unfold main_construction_data_additive_combinatorics_sieve.element_from_galois_index
  exact congrFun ((w.ext_galois_basis β).repr_sum_self _) c

open Classical in
theorem fiber_cardinality_bound_crt_twisted_module_construction (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n H' : ℕ} (hIn : w.monotone_predicate_le ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (h_apply_11 : 1 ≤ H') (hc : 1 ≤ w.supported_by_K_only) (h_sum_bound_24 : (2 * w.supported_by_K_only ^ 3 * H') ^ Fintype.card w.D < P) (c : ZMod P) :
    ((Finset.univ.filter fun θ : Bool × (w.D → Fin H') => ((T.fiber_set_bounded_dependence_structure P n (w.lipschitz_selection_map β θ) : ℤ) : ZMod P) = c).card : ℝ) /
      Fintype.card (Bool × (w.D → Fin H')) ≤ 1 / H' := by
  have h_weighted_homog_sum : P ∈ w.multiplicative_submultiplicative := hIn hP
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.2 (w.ext_galois_basis β).index_nonempty
  have h_prime_ge_one : (1 : ℝ) ≤ H' := by exact_mod_cast h_apply_11
  have hc3 : 1 ≤ w.supported_by_K_only ^ 3 := one_le_pow₀ hc
  have hcc : w.supported_by_K_only ≤ w.supported_by_K_only ^ 3 := le_self_pow₀ hc (by norm_num)
  have hbase : (1 : ℝ) ≤ 2 * w.supported_by_K_only ^ 3 * H' := by nlinarith
  have pow_bound : 2 * w.supported_by_K_only ^ 3 * H' ≤ (2 * w.supported_by_K_only ^ 3 * H') ^ Fintype.card w.D := le_self_pow₀ hbase (by omega)
  have h_m0_lt_p : (T.m₀ : ℝ) < (P : ℕ) := by
    have : w.supported_by_K_only ≤ 2 * w.supported_by_K_only ^ 3 * H' := by nlinarith
    linarith [T.bound_by_k]
  have key : ∀ (b : Bool) (j j' : w.D → Fin H'),
      ((T.fiber_set_bounded_dependence_structure P n (w.lipschitz_selection_map β (b, j)) : ℤ) : ZMod P) = ((T.fiber_set_bounded_dependence_structure P n (w.lipschitz_selection_map β (b, j')) : ℤ) : ZMod P) → j = j' := by
    intro b j j' nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
    have hι : w.ι P h_weighted_homog_sum (T.negated_fin_embedding (w.lipschitz_selection_map β (b, j))) = w.ι P h_weighted_homog_sum (T.negated_fin_embedding (w.lipschitz_selection_map β (b, j'))) := by
      rw [T.iota_of_product_formula hIn hP hn, T.iota_of_product_formula hIn hP hn]
      congr 1
      have := congrArg (algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P)) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation
      simpa only [map_intCast] using this
    have extended_node_to_base : T.negated_fin_embedding (w.lipschitz_selection_map β (b, j)) - T.negated_fin_embedding (w.lipschitz_selection_map β (b, j')) =
        (T.m₀ : 𝓞 L) * (w.element_from_galois_index β j - w.element_from_galois_index β j') := by
      cases b <;> simp only [main_construction_data_additive_combinatorics_sieve.bounded_ideal_data.negated_fin_embedding, main_construction_data_additive_combinatorics_sieve.lipschitz_selection_map, if_true, if_false, Bool.false_eq_true] <;> ring
    have hm : w.ι P h_weighted_homog_sum ((T.m₀ : 𝓞 L) * (w.element_from_galois_index β j - w.element_from_galois_index β j')) = 0 := by
      rw [← extended_node_to_base, map_sub, hι, sub_self]
    have hx : w.gamma_existence_2 P 1 (w.element_from_galois_index β j - w.element_from_galois_index β j') = 0 := by
      rw [map_mul] at hm
      rcases mul_eq_zero.1 hm with h | h
      · exfalso
        rw [w.iota_vanishes_iff_vanishes h_weighted_homog_sum, w.reduction_of_nat_cast h_weighted_homog_sum] at h
        have h_forall_k_j := (CharP.cast_eq_zero_iff (ZMod ((P : ℕ) ^ 1)) ((P : ℕ) ^ 1) T.m₀).1 h
        rw [pow_one] at h_forall_k_j
        have := Nat.le_of_dvd T.m0_pos h_forall_k_j
        have : ((P : ℕ) : ℝ) ≤ T.m₀ := by exact_mod_cast this
        linarith
      · exact (w.iota_vanishes_iff_vanishes h_weighted_homog_sum _).1 h
    by_contra kernel_nonzero
    have hx0 : w.element_from_galois_index β j - w.element_from_galois_index β j' ≠ 0 := by
      intro h0
      apply kernel_nonzero
      funext c
      apply Fin.ext
      have := congrArg (fun v => (w.ext_galois_basis β).repr v c) h0
      simp only [map_sub, Finsupp.sub_apply, repr_of, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    have hdvd := w.P_divides_algebra_norm h_weighted_homog_sum hx
    have norm_zero_2 : Algebra.norm ℤ (w.element_from_galois_index β j - w.element_from_galois_index β j') ≠ 0 := Algebra.norm_ne_zero_iff.2 hx0
    have h_subset_span : ((P : ℕ) : ℝ) ≤ Ideal.absNorm (Ideal.span {w.element_from_galois_index β j - w.element_from_galois_index β j'}) := by
      rw [Ideal.absNorm_span_singleton]
      have := Int.natAbs_le_of_dvd_ne_zero hdvd norm_zero_2
      rw [Int.natAbs_natCast] at this
      exact_mod_cast this
    have h_deg : ∀ c, |(((w.ext_galois_basis β).repr (w.element_from_galois_index β j - w.element_from_galois_index β j') c : ℤ) : ℝ)| ≤ H' := by
      intro c
      rw [map_sub, Finsupp.sub_apply, repr_of, repr_of]
      have h1 : ((j c : ℕ) : ℝ) < H' := by exact_mod_cast (j c).isLt
      have h2 : ((j' c : ℕ) : ℝ) < H' := by exact_mod_cast (j' c).isLt
      have h3 : (0 : ℝ) ≤ ((j c : ℕ) : ℝ) := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ ((j' c : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      push_cast
      constructor <;> linarith
    have hsum : ∑ c, |(((w.ext_galois_basis β).repr (w.element_from_galois_index β j - w.element_from_galois_index β j') c : ℤ) : ℝ)| ≤ w.supported_by_K_only * H' := by
      calc ∑ c, |(((w.ext_galois_basis β).repr (w.element_from_galois_index β j - w.element_from_galois_index β j') c : ℤ) : ℝ)| ≤ ∑ _c : w.D, (H' : ℝ) :=
            Finset.sum_le_sum fun c _ => h_deg c
        _ = (Fintype.card w.D : ℝ) * H' := by simp
        _ ≤ w.supported_by_K_only * H' := mul_le_mul_of_nonneg_right w.entropy_admissible.norm_le_total_norm (by linarith)
    have h_coeff_bound_2 : NumberField.house ((w.element_from_galois_index β j - w.element_from_galois_index β j' : 𝓞 L) : L) ≤ 2 * w.supported_by_K_only ^ 3 * H' := by
      have h1 := (w.entropy_admissible.house β (w.element_from_galois_index β j - w.element_from_galois_index β j')).2
      have h2 : w.supported_by_K_only * ∑ c, |(((w.ext_galois_basis β).repr (w.element_from_galois_index β j - w.element_from_galois_index β j') c : ℤ) : ℝ)| ≤ w.supported_by_K_only * (w.supported_by_K_only * H') :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
      have h3 : w.supported_by_K_only * (w.supported_by_K_only * H') ≤ 2 * w.supported_by_K_only ^ 3 * H' := by nlinarith
      linarith
    have house_pow_le_pow_house := pow_le_pow_left₀ (NumberField.house_nonneg _) h_coeff_bound_2 (Fintype.card w.D)
    have hN := field_absnorm_le_house_pow (w.ext_galois_basis β) (w.element_from_galois_index β j - w.element_from_galois_index β j')
    linarith
  have hcard : (Finset.univ.filter fun θ : Bool × (w.D → Fin H') =>
      ((T.fiber_set_bounded_dependence_structure P n (w.lipschitz_selection_map β θ) : ℤ) : ZMod P) = c).card ≤ 2 := by
    have matrix_right_inverse : ∀ b : Bool, ∑ j : w.D → Fin H',
        (if ((T.fiber_set_bounded_dependence_structure P n (w.lipschitz_selection_map β (b, j)) : ℤ) : ZMod P) = c then 1 else 0) ≤ 1 := by
      intro b
      rw [← Finset.card_filter, Finset.card_le_one]
      intro j hj j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
      exact key b j j' (hj.trans hj'.symm)
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    have := matrix_right_inverse true
    have := matrix_right_inverse false
    omega
  have house_pow_le_pow_house : (H' : ℝ) ≤ (H' : ℝ) ^ Fintype.card w.D := le_self_pow₀ h_prime_ge_one (by omega)
  have h2 : ((Finset.univ.filter fun θ : Bool × (w.D → Fin H') =>
      ((T.fiber_set_bounded_dependence_structure P n (w.lipschitz_selection_map β θ) : ℤ) : ZMod P) = c).card : ℝ) ≤ 2 := by exact_mod_cast hcard
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    div_le_div_iff₀ (by positivity) (by linarith)]
  push_cast
  nlinarith

end main_construction_data_additive_combinatorics_sieve.bounded_ideal_data

end additive_combinatorics_sieve.Field.field_galois_approximation
