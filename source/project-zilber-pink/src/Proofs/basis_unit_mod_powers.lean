module
public import Proofs.basis_evaluation_hom
public import Proofs.crt_decomposition_fibers
public import Proofs.fiber_approximation_measure
public import Proofs.modular_shift_approximation
public import Proofs.event_probability_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant probabilistic_independence_bounds

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem basis_unit_mod_prime_power {P n : ℕ} (hP : P.Prime) (mul_le_mul_right_6 : m = P ^ n) (hn : n ≠ 0)
    (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) : ∃ j, IsUnit (ρ (b j)) := by
  subst mul_le_mul_right_6
  haveI : NeZero (P ^ n) := ⟨pow_ne_zero _ hP.ne_zero⟩
  haveI : Fact (1 < P ^ n) := ⟨Nat.one_lt_pow hn hP.one_lt⟩
  by_contra h
  push_neg at h
  have hdvd : ∀ x : ZMod (P ^ n), ¬ IsUnit x → ∃ y, x = (P : ZMod (P ^ n)) * y := by
    intro x hx
    have hnc : ¬ (x.val).Coprime (P ^ n) := fun hc =>
      hx (by rw [← ZMod.natCast_zmod_val x]; exact (ZMod.isUnit_iff_coprime _ _).2 hc)
    have h_divides_2 : P ∣ x.val := by
      by_contra hnd
      exact hnc (Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hP).2 hnd).symm)
    obtain ⟨k, hk⟩ := h_divides_2
    exact ⟨k, by rw [← ZMod.natCast_zmod_val x, hk]; push_cast; ring⟩
  choose y hy using fun j => hdvd _ (h j)
  have h1 : (1 : ZMod (P ^ n)) = ∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * ρ (b j) := by
    conv_lhs => rw [← map_one ρ, ← b.sum_repr (1 : O)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, zsmul_eq_mul]
  have h2 : (1 : ZMod (P ^ n)) = P * ∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * y j := by
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hy j]
    ring
  have h0 : (1 : ZMod (P ^ n)) = 0 := by
    calc (1 : ZMod (P ^ n)) = 1 ^ n := (one_pow n).symm
      _ = (P : ZMod (P ^ n)) ^ n * (∑ j, ((b.repr 1 j : ℤ) : ZMod (P ^ n)) * y j) ^ n := by
          rw [← mul_pow, ← h2]
      _ = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  exact one_ne_zero h0

theorem ring_hom_map_basis_expansion {q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (x : uniform_ball D q) :
    ρ (inv_apply_2 b x) = ∑ j, (((x j).val : ℕ) : ZMod m) * ρ (b j) := by
  show ρ (∑ c, ((x c).val : ℤ) • b c) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul]
  push_cast
  rfl

namespace ring_hom_basis_split

theorem ring_hom_map_basis_expansion_split_term {q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (x : uniform_ball D q) :
    ρ (inv_apply_2 b x) = (((x j₀).val : ℕ) : ZMod m) * ρ (b j₀) +
      ∑ i : {i // i ≠ j₀}, (((x i.1).val : ℕ) : ZMod m) * ρ (b i.1) := by
  rw [ring_hom_map_basis_expansion, Fintype.sum_eq_add_sum_subtype_ne _ j₀]

end ring_hom_basis_split

theorem existence_good_evaluation_mod_m {q : ℕ} [NeZero m] [NeZero q] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {X : saturation_set → uniform_ball D q} (hX : proper_analytic_action_data X) {Δ : Type}
    {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hXZ : Indep X Z) (hm : m ≤ q) :
    ∃ E : saturation_set → ZMod m, proper_analytic_action_data E ∧ Indep E Z ∧ probability_x (fun ω => E ω ≠ ρ (inv_apply_2 b (X ω))) ≤ (m : ℝ) / q := by
  obtain ⟨j₀, hu⟩ := hρ
  have h_evals_vanish : proper_analytic_action_data (pair_height_add (fun ω => X ω j₀) (fun ω (i : {i // i ≠ j₀}) => X ω i.1)) :=
    independent_family_measure.equiv_preserves_valid_config hX (Equiv.piSplitAt j₀ fun _ => ZMod q)
  obtain ⟨hY, _, h_prob_independence_3⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_evals_vanish
  have h_indep_shifted_pair : Indep (pair_height_add (fun ω => X ω j₀) (fun ω (i : {i // i ≠ j₀}) => X ω i.1)) Z :=
    hXZ.mono (fun ω ω' h => congrArg (fun x : uniform_ball D q => (x j₀, fun i : {i // i ≠ j₀} => x i.1)) h)
      (independent_family_measure.Z_independent_of_itself Z)
  have deriv_norm_sq_integrable := (Indep.shift_associativity h_indep_shifted_pair.symm h_prob_independence_3).2
  obtain ⟨E', h_k_exists_3, h_embedding_exists, h_sum_bound_4⟩ := modular_update_probability.basis_reindex_existence hm hY deriv_norm_sq_integrable
  have hs := Indep.apply_equiv_x h_k_exists_3 h_embedding_exists fun w : Δ × ({i // i ≠ j₀} → ZMod q) =>
    (Units.mulRight hu.unit).trans
      (Equiv.addRight (∑ i : {i // i ≠ j₀}, (((w.2 i).val : ℕ) : ZMod m) * ρ (b i.1)))
  refine ⟨_, hs.1, hs.2.mono (independent_family_measure.Z_independent_of_itself _) (independent_family_measure.array_satisfies_property_with_shift _ _), ?_⟩
  refine (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun ω hω => ?_).trans h_sum_bound_4
  intro heq
  apply hω
  rw [ring_hom_basis_split.ring_hom_map_basis_expansion_split_term b ρ j₀, ← heq]
  simp [IsUnit.unit_spec]

theorem multi_basis_approximation_mod_m {σ : Type} [Fintype σ] [DecidableEq σ] [NeZero m] (b : σ → Module.Basis D ℤ O)
    {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → saturation_set → uniform_ball D (q α)} (hX : proper_analytic_action_data fun o α => X α o)
    {Δ : Type} {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (F : σ → saturation_set → uniform_ball D m) (Q : (α : σ) → saturation_set → (D → Fin (q α / m))),
      proper_analytic_action_data (fun o α => (F α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => F α o), (fun α => Q α o))) Z ∧
        ∀ α, probability_x (fun o => inv_apply_2 (b α) (X α o) ≠
          inv_apply_2 (b α) (F α o) + (m : ℤ) • ∑ j, ((Q α o j : ℕ) : ℤ) • b α j) ≤
            Fintype.card D * (m : ℝ) / q α :=
  measure_union_lattice_approximation.approximation_by_small_fiber b hX one_point_weighted_sum_probabilistic_independence_bounds hXZ hm

end additive_combinatorics_sieve.Field
