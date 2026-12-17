import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.congruence_norm_subgroups
import Proofs.ideal_valuation_bounds

namespace invariant_function_structure.hecke_characters_and_lseries.covering_map_topology.valuation_index_bounds

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem n_torsion_bound_in_quotient_ring {n : ℕ} (hn : 0 < n) {z : 𝓞 K} (hz : IsPrimitiveRoot z n)
    (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ)
    (hk : artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {(n : 𝓞 K)}) p ≤ k) :
    Nat.card {x : (𝓞 K ⧸ p ^ k)ˣ // x ^ n = 1} ≤
      n * Ideal.absNorm p ^ artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {(n : 𝓞 K)}) p := by
  classical
  set v := artin_l_frobenius.congruence_subgroups_units.summand_weight K (Ideal.span {(n : 𝓞 K)}) p with boolean_component_weight
  let M : Submodule (𝓞 K) (𝓞 K ⧸ p ^ k) := Submodule.map (p ^ k).mkQ (p ^ (k - v))
  have key : ∀ x : {x : (𝓞 K ⧸ p ^ k)ˣ // x ^ n = 1}, ∃ j : Fin n,
      ((x.1 : 𝓞 K ⧸ p ^ k) - Ideal.Quotient.mk (p ^ k) (z ^ (j : ℕ))) ∈ M := by
    intro x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.1 : 𝓞 K ⧸ p ^ k)
    have h_y_pow_ne_zero : y ^ n - 1 ∈ p ^ k := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, hy,
        ← Units.val_pow_eq_pow_val, x.2, Units.val_one, sub_self]
    obtain ⟨j, hj, hmem⟩ := primitive_root_approx_mod_ideal_pow hn hz p hp k hk y h_y_pow_ne_zero
    refine ⟨⟨j, hj⟩, Submodule.mem_map.mpr ⟨y - z ^ j, hmem, ?_⟩⟩
    rw [← hy, ← map_sub]
    rfl
  have hcard : Nat.card M * Ideal.absNorm p ^ (k - v) = Ideal.absNorm p ^ k := by
    have := Submodule.card_quotient_mul_card_quotient (p ^ (k - v)) (p ^ k)
      (Ideal.pow_le_pow_right (Nat.sub_le k v))
    rw [← map_pow, ← map_pow, Ideal.absNorm_apply, Ideal.absNorm_apply,
      Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact this
  have hN : Ideal.absNorm p ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have hM : Nat.card M = Ideal.absNorm p ^ v := by
    have h2 : Ideal.absNorm p ^ k = Ideal.absNorm p ^ v * Ideal.absNorm p ^ (k - v) := by
      rw [← pow_add, Nat.add_sub_cancel' hk]
    rw [h2] at hcard
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (pow_ne_zero _ hN)) hcard
  have : Finite M := Nat.finite_of_card_ne_zero (by rw [hM]; exact pow_ne_zero _ hN)
  choose j hj using key
  let f : {x : (𝓞 K ⧸ p ^ k)ˣ // x ^ n = 1} → Fin n × M := fun x => (j x, ⟨_, hj x⟩)
  have hf : Function.Injective f := by
    intro x x' hxx
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at hxx
    obtain ⟨h1, h2⟩ := hxx
    rw [h1] at h2
    exact Subtype.ext (Units.ext (sub_left_injective h2))
  calc Nat.card {x : (𝓞 K ⧸ p ^ k)ˣ // x ^ n = 1} ≤ Nat.card (Fin n × M) :=
        Nat.card_le_card_of_injective f hf
    _ = n * Ideal.absNorm p ^ v := by rw [Nat.card_prod, Nat.card_fin, hM]

end

end invariant_function_structure.hecke_characters_and_lseries.covering_map_topology.valuation_index_bounds
