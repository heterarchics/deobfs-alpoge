module
public import Proofs.basis_repr_zmod_quotient

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant probabilistic_independence_bounds

theorem translation_invariant_measure_approximation {A Γ Δ T : Type} [AddCommGroup A] [Fintype A] [AddCommGroup Δ] [Fintype Δ] [Fintype T]
    [Nonempty T] (Z : saturation_set → A × Γ) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (t : T → A)
    (hinv : ∀ (i : T) (S : Set (A × Γ)), probability_x (fun ω => Z ω ∈ S) = probability_x (fun ω => ((Z ω).1 + t i, (Z ω).2) ∈ S))
    (κ : A → Δ) (φ : T ≃ Δ) {τ : ℝ}
    (hτ : (∑ i, probability_x (fun ω => κ ((Z ω).1 + t i) ≠ κ (Z ω).1 + φ i)) / Fintype.card T ≤ τ) (S : Set (Δ × Γ)) :
    |probability_x (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) -
                   (∑ c : Δ, probability_x (fun ω => (c, (Z ω).2) ∈ S)) / Fintype.card Δ| ≤ τ := by
  classical
  have hloc : ∀ {Θ : Type} (f : A × Γ → Θ), Loc fun ω => f (Z ω) := fun f =>
    modular_update_probability.loc_pair_fst_snd one_point_weighted_sum_probabilistic_independence_bounds (modular_update_probability.loc_const ()) (fun z (_ : Unit) => f z)
  have e1 : ∀ c : Δ, probability_x (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S) =
      ∑ w : Δ, probability_x (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := fun c =>
    modular_update_probability.prob_law_total (hloc fun z => (κ z.1 + c, z.2) ∈ S) (hloc fun z => κ z.1) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
  have e2 : ∀ c : Δ, probability_x (fun ω => (c, (Z ω).2) ∈ S) =
      ∑ w : Δ, probability_x (fun ω => (c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := fun c =>
    modular_update_probability.prob_law_total (hloc fun z => (c, z.2) ∈ S) (hloc fun z => κ z.1) (s := Finset.univ)
      (fun _ => Finset.mem_univ _)
  have hsum : ∑ c : Δ, probability_x (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S) =
      ∑ c : Δ, probability_x (fun ω => (c, (Z ω).2) ∈ S) := by
    calc ∑ c : Δ, probability_x (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S)
        = ∑ c : Δ, ∑ w : Δ, probability_x (fun ω => (w + c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [e1 c]
          refine Finset.sum_congr rfl fun w _ => modular_update_probability.probability_congr fun ω => ?_
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h2 ▸ h1, h2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h2.symm ▸ h1, h2⟩
      _ = ∑ w : Δ, ∑ c : Δ, probability_x (fun ω => (w + c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) :=
          Finset.sum_comm
      _ = ∑ w : Δ, ∑ c : Δ, probability_x (fun ω => (c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          exact Fintype.sum_equiv (Equiv.addLeft w) _ _ (fun c => rfl)
      _ = ∑ c : Δ, ∑ w : Δ, probability_x (fun ω => (c, (Z ω).2) ∈ S ∧ κ (Z ω).1 = w) :=
          Finset.sum_comm
      _ = ∑ c : Δ, probability_x (fun ω => (c, (Z ω).2) ∈ S) :=
          Finset.sum_congr rfl fun c _ => (e2 c).symm
  have hasFDeriv_re_of_hasDerivAt : ∑ i : T, probability_x (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S) =
      ∑ c : Δ, probability_x (fun ω => (κ (Z ω).1 + c, (Z ω).2) ∈ S) :=
    Fintype.sum_equiv φ _ _ (fun i => rfl)
  have hcard : (Fintype.card T : ℝ) = Fintype.card Δ := by exact_mod_cast Fintype.card_congr φ
  have hpos : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have hp : ∀ i : T, probability_x (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) =
      probability_x (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) := fun i =>
    hinv i {z | (κ z.1, z.2) ∈ S}
  have hq : ∀ i : T, |probability_x (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
      probability_x (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S)| ≤
      probability_x (fun ω => κ ((Z ω).1 + t i) ≠ κ (Z ω).1 + φ i) := fun i =>
    (modular_update_probability.prob_coupling_symmetric (fun ω => (κ ((Z ω).1 + t i), (Z ω).2))
      (fun ω => (κ (Z ω).1 + φ i, (Z ω).2)) (· ∈ S)).trans
      (modular_update_probability.density_monotone_equidistribution_zeta_properties_3 fun ω h h' => h (Prod.ext h' rfl))
  have hconst : ∑ i : T, probability_x (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) =
      (Fintype.card T : ℝ) * probability_x (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) := by
    rw [← Finset.sum_congr rfl fun i _ => hp i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum, ← hasFDeriv_re_of_hasDerivAt, ← hcard]
  calc |probability_x (fun ω => (κ (Z ω).1, (Z ω).2) ∈ S) -
        (∑ i : T, probability_x (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S)) / Fintype.card T|
      = |(∑ i : T, (probability_x (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
          probability_x (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S))) / Fintype.card T| := by
        rw [Finset.sum_sub_distrib, hconst]
        congr 1
        field_simp
    _ = |∑ i : T, (probability_x (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
          probability_x (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S))| / Fintype.card T := by
        rw [abs_div, abs_of_pos hpos]
    _ ≤ (∑ i : T, |probability_x (fun ω => (κ ((Z ω).1 + t i), (Z ω).2) ∈ S) -
          probability_x (fun ω => (κ (Z ω).1 + φ i, (Z ω).2) ∈ S)|) / Fintype.card T := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ i : T, probability_x (fun ω => κ ((Z ω).1 + t i) ≠ κ (Z ω).1 + φ i)) / Fintype.card T := by
        gcongr with i
        exact hq i
    _ ≤ τ := hτ

end additive_combinatorics_sieve.Field
