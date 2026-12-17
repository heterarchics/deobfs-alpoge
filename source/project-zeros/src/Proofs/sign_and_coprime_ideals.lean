import Mathlib
import Proofs.hecke_character_lseries
import Proofs.coprime_ideal_quotient
import Proofs.zmod2_sign_maps

namespace invariant_function_structure

namespace artin_l_frobenius

namespace sign_maps_zeta_bounds

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

private theorem well_defined_on_eq_ideals {I J : Ideal (𝓞 K)} (h : I = J) (hI : I ≠ ⊥ ∧ IsCoprime I m)
    (left_kernel_of_one_minus_eps : J ≠ ⊥ ∧ IsCoprime J m) : mk_coprime_ideal_class (M := M) hI = mk_coprime_ideal_class left_kernel_of_one_minus_eps := by
  subst h; rfl

private theorem real_embedding_nonzero (v : {v : InfinitePlace K // v.IsReal}) {a : 𝓞 K} (ha : a ≠ 0) :
    embedding_of_isReal v.2 (a : K) ≠ 0 := by
  rw [map_ne_zero]
  exact_mod_cast ha

private theorem coe_mul_ring_hom (a b : 𝓞 K) : ((a * b : 𝓞 K) : K) = (a : K) * (b : K) := by
  push_cast; ring

private theorem unit_in_ideal_mul {a b : 𝓞 K} (h1 : a - 1 ∈ m) (h_coeff_eq_5 : b - 1 ∈ m) :
    a * b - 1 ∈ m := by
  have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [e]; exact m.add_mem (m.mul_mem_right b h1) h_coeff_eq_5

private theorem equal_for_sign_agreeing_elements {a b : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) (hb : b ≠ 0)
    (h_coeff_eq_5 : b - 1 ∈ m)
    (hs : ∀ v ∈ complex_places_filter K M,
      (0 < embedding_of_isReal v.2 (a : K) ↔ 0 < embedding_of_isReal v.2 (b : K))) :
    mk_coprime_ideal_class (M := M) (span_coprime_of_congruent_one ha h1) = mk_coprime_ideal_class (span_coprime_of_congruent_one hb h_coeff_eq_5) := by
  rw [mk_eq_iff_congruent]
  have h_div_lt_val : (1 : Ideal (𝓞 M)) ≠ ⊥ := by rw [Ideal.one_eq_top]; exact top_ne_bot
  refine ⟨b * b, a * b, 1, 1, ⟨mul_ne_zero hb hb, unit_in_ideal_mul h_coeff_eq_5 h_coeff_eq_5, ?_⟩,
    ⟨mul_ne_zero ha hb, unit_in_ideal_mul h1 h_coeff_eq_5, ?_⟩, h_div_lt_val, h_div_lt_val,
    isCoprime_one_left, isCoprime_one_left, ?_⟩
  · intro v _
    rw [coe_mul_ring_hom, map_mul]
    exact mul_self_pos.mpr (real_embedding_nonzero v hb)
  · intro v boolean_component_weight
    rw [coe_mul_ring_hom, map_mul]
    rcases lt_or_gt_of_ne (real_embedding_nonzero v ha) with hneg | hpos
    · have number_field_height_bound_main : embedding_of_isReal v.2 (b : K) < 0 := by
        rcases lt_or_gt_of_ne (real_embedding_nonzero v hb) with h | h
        · exact h
        · exact absurd ((hs v boolean_component_weight).mpr h) (not_lt.mpr hneg.le)
      exact mul_pos_of_neg_of_neg hneg number_field_height_bound_main
    · exact mul_pos hpos ((hs v boolean_component_weight).mp hpos)
  · rw [map_one, mul_one, mul_one, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton, show b * b * a = a * b * b by ring]

private noncomputable def sign_at_real_places (a : 𝓞 K) : {v // v ∈ complex_places_filter K M} → ℤˣ :=
  fun v => if 0 < embedding_of_isReal v.1.2 (a : K) then 1 else -1

private theorem sign_of_one_is_one : sign_at_real_places (M := M) (1 : 𝓞 K) = 1 := by
  funext v
  simp [sign_at_real_places]

private theorem sign_multiplicative {a b : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0) :
    sign_at_real_places (M := M) (a * b) = sign_at_real_places (M := M) a * sign_at_real_places (M := M) b := by
  funext v
  simp only [sign_at_real_places, Pi.mul_apply, coe_mul_ring_hom, map_mul]
  rcases lt_or_gt_of_ne (real_embedding_nonzero v.1 ha) with h | h <;>
  rcases lt_or_gt_of_ne (real_embedding_nonzero v.1 hb) with h' | h'
  · rw [if_pos (mul_pos_of_neg_of_neg h h'), if_neg (not_lt.mpr h.le), if_neg (not_lt.mpr h'.le)]
    simp
  · rw [if_neg (not_lt.mpr (mul_neg_of_neg_of_pos h h').le), if_neg (not_lt.mpr h.le), if_pos h']
    simp
  · rw [if_neg (not_lt.mpr (mul_neg_of_pos_of_neg h h').le), if_pos h, if_neg (not_lt.mpr h'.le)]
    simp
  · rw [if_pos (mul_pos h h'), if_pos h, if_pos h']
    simp

private theorem sign_preservation_under_congruence {a b : 𝓞 K} (h : sign_at_real_places (M := M) a = sign_at_real_places (M := M) b) :
    ∀ v ∈ complex_places_filter K M,
      (0 < embedding_of_isReal v.2 (a : K) ↔ 0 < embedding_of_isReal v.2 (b : K)) := by
  intro v boolean_component_weight
  have e := congrFun h ⟨v, boolean_component_weight⟩
  simp only [sign_at_real_places] at e
  by_cases ha : 0 < embedding_of_isReal v.2 (a : K) <;>
    by_cases hb : 0 < embedding_of_isReal v.2 (b : K)
  · exact iff_of_true ha hb
  · rw [if_pos ha, if_neg hb] at e
    exact absurd e (by decide)
  · rw [if_neg ha, if_pos hb] at e
    exact absurd e (by decide)
  · exact iff_of_false ha hb

private def congruence_sign_subgroup : Subgroup ({v // v ∈ complex_places_filter K M} → ℤˣ) where
  carrier := {u | ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ sign_at_real_places (M := M) a = u}
  one_mem' := ⟨1, one_ne_zero, by simp, sign_of_one_is_one⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, h1, rfl⟩ ⟨b, hb, h_coeff_eq_5, rfl⟩
    exact ⟨a * b, mul_ne_zero ha hb, unit_in_ideal_mul h1 h_coeff_eq_5, sign_multiplicative ha hb⟩
  inv_mem' := by
    rintro _ ⟨a, ha, h1, rfl⟩
    refine ⟨a, ha, h1, ?_⟩
    funext v
    simp [Int.units_inv_eq_self]

private theorem congruence_sign_subgroup_mem_iff {u : {v // v ∈ complex_places_filter K M} → ℤˣ} :
    u ∈ congruence_sign_subgroup (M := M) (m := m) ↔ ∃ a : 𝓞 K, a ≠ 0 ∧ a - 1 ∈ m ∧ sign_at_real_places (M := M) a = u := Iff.rfl

private noncomputable def sign_character_eval (χ : coprime_ideal_quotient_type K M m →* ℂˣ) (x : congruence_sign_subgroup (M := M) (m := m)) : ℂˣ :=
  χ (mk_coprime_ideal_class (span_coprime_of_congruent_one (congruence_sign_subgroup_mem_iff.mp x.2).choose_spec.1 (congruence_sign_subgroup_mem_iff.mp x.2).choose_spec.2.1))

private theorem sign_character_eval_consistent (χ : coprime_ideal_quotient_type K M m →* ℂˣ) (x : congruence_sign_subgroup (M := M) (m := m)) {a : 𝓞 K} (ha : a ≠ 0)
    (h1 : a - 1 ∈ m) (hs : sign_at_real_places (M := M) a = x) : sign_character_eval χ x = χ (mk_coprime_ideal_class (span_coprime_of_congruent_one ha h1)) := by
  unfold sign_character_eval
  congr 1
  exact equal_for_sign_agreeing_elements (congruence_sign_subgroup_mem_iff.mp x.2).choose_spec.1 (congruence_sign_subgroup_mem_iff.mp x.2).choose_spec.2.1 ha h1
    (sign_preservation_under_congruence ((congruence_sign_subgroup_mem_iff.mp x.2).choose_spec.2.2.trans hs.symm))

private noncomputable def sign_character_homomorphism (χ : coprime_ideal_quotient_type K M m →* ℂˣ) : congruence_sign_subgroup (M := M) (m := m) →* ℂˣ where
  toFun := sign_character_eval χ
  map_one' := by
    rw [sign_character_eval_consistent χ 1 one_ne_zero (by simp) sign_of_one_is_one,
      well_defined_on_eq_ideals Ideal.span_singleton_one _ (top_ideal_coprime m), mk_top_ideal_eq_one, map_one]
  map_mul' x y := by
    obtain ⟨a, ha, h1, hx⟩ := congruence_sign_subgroup_mem_iff.mp x.2
    obtain ⟨b, hb, h_coeff_eq_5, hy⟩ := congruence_sign_subgroup_mem_iff.mp y.2
    rw [sign_character_eval_consistent χ x ha h1 hx, sign_character_eval_consistent χ y hb h_coeff_eq_5 hy,
      sign_character_eval_consistent χ (x * y) (mul_ne_zero ha hb) (unit_in_ideal_mul h1 h_coeff_eq_5)
        (by rw [sign_multiplicative ha hb, hx, hy]; rfl),
      well_defined_on_eq_ideals (Ideal.span_singleton_mul_span_singleton a b).symm _
        (ideal_coprime_mul (span_coprime_of_congruent_one ha h1) (span_coprime_of_congruent_one hb h_coeff_eq_5)), mk_mul_homomorphism, map_mul]

private theorem sign_hom_coeval (χ : coprime_ideal_quotient_type K M m →* ℂˣ) (x : congruence_sign_subgroup (M := M) (m := m)) : sign_character_homomorphism χ x = sign_character_eval χ x := rfl

theorem hecke_char_product_formula (χ : coprime_ideal_quotient_type K M m →* ℂˣ) :
    ∃ A : Finset {v : InfinitePlace K // v.IsReal}, ∀ (a : 𝓞 K) (ha : a ≠ 0) (h1 : a - 1 ∈ m),
      (χ (mk_coprime_ideal_class (M := M) (span_coprime_of_congruent_one ha h1)) : ℂ) =
        ∏ v ∈ A, sign_as_complex (embedding_of_isReal v.2 (a : K)) := by
  obtain ⟨A₀, hA₀⟩ := factors_through_finite_product (congruence_sign_subgroup (M := M) (m := m)) (sign_character_homomorphism χ)
  refine ⟨A₀.map (Function.Embedding.subtype _), fun a ha h1 => ?_⟩
  have hx : sign_at_real_places (M := M) a ∈ congruence_sign_subgroup (M := M) (m := m) := ⟨a, ha, h1, rfl⟩
  have e := hA₀ ⟨sign_at_real_places (M := M) a, hx⟩
  rw [sign_hom_coeval, sign_character_eval_consistent χ _ ha h1 rfl] at e
  rw [e, Finset.prod_map]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [sign_at_real_places, Function.Embedding.coe_subtype, sign_as_complex]
  by_cases h : 0 < embedding_of_isReal v.1.2 (a : K)
  · simp [h]
  · simp [h]

end sign_maps_zeta_bounds

end artin_l_frobenius

end invariant_function_structure
