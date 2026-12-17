import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta
import Proofs.gauss_sum_properties

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
open Ideal in
private theorem is_coprime_span_singleton_iff (I : Ideal (𝓞 K)) (a : 𝓞 K) :
    IsCoprime (span {a}) I ↔ ∃ u : 𝓞 K, u * a - 1 ∈ I := by
  rw [Ideal.isCoprime_iff_exists]
  constructor
  · rintro ⟨i, hi, j, hj, hij⟩
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.mp hi
    refine ⟨u, ?_⟩
    have : u * a - 1 = -j := by rw [← hij]; ring
    rw [this]
    exact I.neg_mem hj
  · rintro ⟨u, hu⟩
    refine ⟨u * a, Ideal.mem_span_singleton'.mpr ⟨u, rfl⟩, 1 - u * a, ?_, by ring⟩
    have : 1 - u * a = -(u * a - 1) := by ring
    rw [this]
    exact I.neg_mem hu

open Ideal in
private theorem character_value_eq_one_at_trivial_modulus (c : HeckeCharacter K) (htop : c.modulus = ⊤) (a : 𝓞 K) :
    gauss_sum_component c a = 1 := by
  by_cases ha : a = 0
  · simp [gauss_sum_component, ha, htop]
  · have h1 : c.toFun (span {a}) = real_place_product c.real_infinite_places (a : K) := by
      rw [c.map_span a ha (by rw [htop]; exact Submodule.mem_top)]
      rfl
    have ha' : (a : K) ≠ 0 := by exact_mod_cast ha
    simp only [gauss_sum_component, ha, ite_false]
    rw [h1, sign_product_self_eq_one _ ha']

open Ideal in
private theorem character_value_eq_zero_in_modulus (c : HeckeCharacter K) (htop : c.modulus ≠ ⊤) {a : 𝓞 K}
    (ha : a ∈ c.modulus) : gauss_sum_component c a = 0 := by
  by_cases h0 : a = 0
  · simp [gauss_sum_component, h0, htop]
  · have kernel_nonzero_2 : span {a} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact h0
    have hnc : ¬ IsCoprime (span {a}) c.modulus := by
      rw [is_coprime_span_singleton_iff]
      rintro ⟨u, hu⟩
      apply htop
      rw [Ideal.eq_top_iff_one]
      have : (1 : 𝓞 K) = u * a - (u * a - 1) := by ring
      rw [this]
      exact c.modulus.sub_mem (c.modulus.mul_mem_left u ha) hu
    have hz : c.toFun (span {a}) = 0 := ((c.eq_zero_iff _ kernel_nonzero_2).mpr hnc)
    simp only [gauss_sum_component, h0, ite_false]
    rw [hz, zero_mul]

open Ideal in
private theorem character_value_eq_one_congruent_one (c : HeckeCharacter K) {x : 𝓞 K} (hx : x ≠ 0)
    (h : x - 1 ∈ c.modulus) : gauss_sum_component c x = 1 := by
  have h1 : c.toFun (span {x}) = real_place_product c.real_infinite_places (x : K) := by
    rw [c.map_span x hx h]
    rfl
  have hx' : (x : K) ≠ 0 := by exact_mod_cast hx
  simp only [gauss_sum_component, hx, ite_false]
  rw [h1, sign_product_self_eq_one _ hx']

open Ideal in
theorem character_value_respects_modulus_congruence (c : HeckeCharacter K) {a b : 𝓞 K} (h : a - b ∈ c.modulus) :
    gauss_sum_component c a = gauss_sum_component c b := by
  by_cases htop : c.modulus = ⊤
  · rw [character_value_eq_one_at_trivial_modulus c htop, character_value_eq_one_at_trivial_modulus c htop]
  by_cases haM : a ∈ c.modulus
  · have bm_def : b ∈ c.modulus := by
      have : b = a - (a - b) := by ring
      rw [this]; exact c.modulus.sub_mem haM h
    rw [character_value_eq_zero_in_modulus c htop haM, character_value_eq_zero_in_modulus c htop bm_def]
  have bm_def : b ∉ c.modulus := by
    intro hb
    apply haM
    have : a = (a - b) + b := by ring
    rw [this]; exact c.modulus.add_mem h hb
  have ha0 : a ≠ 0 := fun h0 => haM (h0 ▸ c.modulus.zero_mem)
  have corollary_Q : b ≠ 0 := fun h0 => bm_def (h0 ▸ c.modulus.zero_mem)
  by_cases co_intertwining : IsCoprime (span {a}) c.modulus
  · obtain ⟨u, hu⟩ := (is_coprime_span_singleton_iff _ a).mp co_intertwining
    have select_local_pick_structure : u * b - 1 ∈ c.modulus := by
      have : u * b - 1 = (u * a - 1) - u * (a - b) := by ring
      rw [this]
      exact c.modulus.sub_mem hu (c.modulus.mul_mem_left u h)
    have kernel_nonzero_2 : ∀ {x : 𝓞 K}, x - 1 ∈ c.modulus → x ≠ 0 := by
      intro x hx hx0
      apply htop
      rw [Ideal.eq_top_iff_one]
      have : (1 : 𝓞 K) = -(x - 1) := by rw [hx0]; ring
      rw [this]; exact c.modulus.neg_mem hx
    have idempotent_commutes_with_a := character_value_eq_one_congruent_one c (kernel_nonzero_2 hu) hu
    have matrix_dim := character_value_eq_one_congruent_one c (kernel_nonzero_2 select_local_pick_structure) select_local_pick_structure
    rw [map_mul_mellin_transform_zeta] at idempotent_commutes_with_a matrix_dim
    have hu0 : gauss_sum_component c u ≠ 0 := by
      intro h0; rw [h0, zero_mul] at idempotent_commutes_with_a; exact zero_ne_one idempotent_commutes_with_a
    exact mul_left_cancel₀ hu0 (idempotent_commutes_with_a.trans matrix_dim.symm)
  · have hcb : ¬ IsCoprime (span {b}) c.modulus := by
      intro hcb
      apply co_intertwining
      obtain ⟨u, hu⟩ := (is_coprime_span_singleton_iff _ b).mp hcb
      refine (is_coprime_span_singleton_iff _ a).mpr ⟨u, ?_⟩
      have : u * a - 1 = (u * b - 1) + u * (a - b) := by ring
      rw [this]
      exact c.modulus.add_mem hu (c.modulus.mul_mem_left u h)
    have hna : span {a} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact ha0
    have hnb : span {b} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact corollary_Q
    have complex_norm_bound : c.toFun (span {a}) = 0 := (c.eq_zero_iff _ hna).mpr co_intertwining
    have map_to_V : c.toFun (span {b}) = 0 := (c.eq_zero_iff _ hnb).mpr hcb
    simp only [gauss_sum_component, ha0, corollary_Q, ite_false]
    rw [complex_norm_bound, map_to_V, zero_mul, zero_mul]

end mellin_transform_zeta

end invariant_function_structure
