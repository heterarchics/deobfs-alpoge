module
public import Proofs.basis_evaluation_hom
public import Proofs.crt_gauss_sum_decompose
public import Proofs.measure_union_approximation
public import Proofs.modular_shift_approximation
public import Proofs.event_probability_bounds

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant probabilistic_independence_bounds

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}

theorem basis_unit_mod_prime_power {P n : ℕ} (hP : P.Prime) (mul_le_mul_right_3 : m = P ^ n) (hn : n ≠ 0)
    (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) : ∃ j, IsUnit (ρ (b j)) := by
  subst mul_le_mul_right_3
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

theorem ring_hom_map_basis_expansion {q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (x : vec_mod_q D q) :
    ρ (lift_vec_to_O b x) = ∑ j, (((x j).val : ℕ) : ZMod m) * ρ (b j) := by
  show ρ (∑ c, ((x c).val : ℤ) • b c) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul, zsmul_eq_mul]
  push_cast
  rfl

namespace ring_hom_basis_split

theorem ring_hom_map_basis_expansion_split_term {q : ℕ} (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m) (j₀ : D) (x : vec_mod_q D q) :
    ρ (lift_vec_to_O b x) = (((x j₀).val : ℕ) : ZMod m) * ρ (b j₀) +
      ∑ i : {i // i ≠ j₀}, (((x i.1).val : ℕ) : ZMod m) * ρ (b i.1) := by
  rw [ring_hom_map_basis_expansion, Fintype.sum_eq_add_sum_subtype_ne _ j₀]

end ring_hom_basis_split

theorem existence_good_evaluation_mod_m {q : ℕ} [NeZero m] [NeZero q] (b : Module.Basis D ℤ O) (ρ : O →+* ZMod m)
    (hρ : ∃ j, IsUnit (ρ (b j))) {X : product_finite_type → vec_mod_q D q} (hX : uniform_random_variable X) {Δ : Type}
    {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hXZ : Indep X Z) (hm : m ≤ q) :
    ∃ E : product_finite_type → ZMod m, uniform_random_variable E ∧ Indep E Z ∧ probability_x (fun ω => E ω ≠ ρ (lift_vec_to_O b (X ω))) ≤ (m : ℝ) / q := by
  obtain ⟨j₀, hu⟩ := hρ
  have h_evals_vanish : uniform_random_variable (shifted_pair (fun ω => X ω j₀) (fun ω (i : {i // i ≠ j₀}) => X ω i.1)) :=
    independent_family_measure.indep_equiv_map hX (Equiv.piSplitAt j₀ fun _ => ZMod q)
  obtain ⟨hY, _, h_prob_independence_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_evals_vanish
  have h_indep_shifted_pair : Indep (shifted_pair (fun ω => X ω j₀) (fun ω (i : {i // i ≠ j₀}) => X ω i.1)) Z :=
    hXZ.mono (fun ω ω' h => congrArg (fun x : vec_mod_q D q => (x j₀, fun i : {i // i ≠ j₀} => x i.1)) h)
      (independent_family_measure.indep_self Z)
  have deriv_norm_sq_integrable := (Indep.associativity_x h_indep_shifted_pair.symm h_prob_independence_2).2
  obtain ⟨E', h_k_exists_2, h_embedding_exists, h_sum_bound_3⟩ := modular_update_probability.basis_reindex_existence hm hY deriv_norm_sq_integrable
  have hs := Indep.rel_update h_k_exists_2 h_embedding_exists fun w : Δ × ({i // i ≠ j₀} → ZMod q) =>
    (Units.mulRight hu.unit).trans
      (Equiv.addRight (∑ i : {i // i ≠ j₀}, (((w.2 i).val : ℕ) : ZMod m) * ρ (b i.1)))
  refine ⟨_, hs.1, hs.2.mono (independent_family_measure.indep_self _) (independent_family_measure.indep_left _ _), ?_⟩
  refine (modular_update_probability.entropy_monotone_in_event fun ω hω => ?_).trans h_sum_bound_3
  intro heq
  apply hω
  rw [ring_hom_basis_split.ring_hom_map_basis_expansion_split_term b ρ j₀, ← heq]
  simp [IsUnit.unit_spec]

theorem multi_basis_approximation_mod_m {σ : Type} [Fintype σ] [DecidableEq σ] [NeZero m] (b : σ → Module.Basis D ℤ O)
    {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → product_finite_type → vec_mod_q D (q α)} (hX : uniform_random_variable fun o α => X α o)
    {Δ : Type} {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hXZ : Indep (fun o α => X α o) Z) (hm : ∀ α, m ≤ q α) :
    ∃ (F : σ → product_finite_type → vec_mod_q D m) (Q : (α : σ) → product_finite_type → (D → Fin (q α / m))),
      uniform_random_variable (fun o α => (F α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => F α o), (fun α => Q α o))) Z ∧
        ∀ α, probability_x (fun o => lift_vec_to_O (b α) (X α o) ≠
          lift_vec_to_O (b α) (F α o) + (m : ℤ) • ∑ j, ((Q α o j : ℕ) : ℤ) • b α j) ≤
            Fintype.card D * (m : ℝ) / q α :=
  measure_union_lattice_approximation.approximation_by_small_fiber b hX one_point_weighted_sum_probabilistic_independence_bounds hXZ hm

end additive_combinatorics_sieve.Field
