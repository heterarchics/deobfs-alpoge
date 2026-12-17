module
public import Proofs.trdeg_algebraic_independence_transfer
public import Proofs.bounded_polynomial_transfer

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.galois_valuation_degree_bounds
open MvPolynomial bounded_polynomial_transfer

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  {c : coordinate_function_structure law V}

theorem difference_preserves_degree_bound {α β : V → V} {D : ℕ} (hα : bounded_polynomial_transfer_2 c α D)
    (hβ : bounded_polynomial_transfer_2 c β D) : bounded_polynomial_transfer_2 c (fun v => α v - β v) ((law_total_degree law + 2) * D) := by
  simpa using hα.sub_2 hβ

theorem zero_map_degree_bound_galois_valuation_degree_bounds {P : V → V} {d : ℕ} (hP : bounded_polynomial_transfer_2 c P d) :
    bounded_polynomial_transfer_2 c (fun _ => 0) ((law_total_degree law + 2) * d) := by
  simpa using difference_preserves_degree_bound hP hP

theorem height_bound_nat_smul {P : V → V} {d : ℕ} (hP : bounded_polynomial_transfer_2 c P d) :
    ∀ t m : ℕ, m < 2 ^ t → bounded_polynomial_transfer_2 c (fun v => m • P v) ((law_total_degree law + 2) ^ (4 * t + 1) * d) := by
  set E := law_total_degree law + 2
  have fourier_parity : 0 < E := by omega
  intro t
  induction t with
  | zero =>
    intro m hm
    obtain rfl : m = 0 := by simpa using hm
    simpa using zero_map_degree_bound_galois_valuation_degree_bounds hP
  | succ t ih =>
    intro m hm
    set A := E ^ (4 * t + 1) * d with hA
    have h_val_nonneg : d ≤ A := Nat.le_mul_of_pos_left d (by positivity)
    have subalgebra_le_e : E * d ≤ A :=
      Nat.mul_le_mul_right d (by simpa using Nat.pow_le_pow_right fourier_parity (show 1 ≤ 4 * t + 1 by omega))
    have h_le_sup_left : A ≤ E * A := Nat.le_mul_of_pos_left A fourier_parity
    have house_pow_le_pow_house : E ^ (4 * (t + 1) + 1) * d = E ^ 4 * A := by
      rw [hA, show 4 * (t + 1) + 1 = 4 + (4 * t + 1) by ring, pow_add, mul_assoc]
    obtain ⟨k, hm'⟩ := Nat.even_or_odd' m
    have hk : k < 2 ^ t := by rcases hm' with rfl | rfl <;> (rw [pow_succ] at hm; omega)
    have hK := ih k hk
    have morphism_evaluation_at_points := (zero_map_degree_bound_galois_valuation_degree_bounds hP).mono subalgebra_le_e
    have hneg : bounded_polynomial_transfer_2 c (fun v => -(k • P v)) (E * A) := by simpa using difference_preserves_degree_bound morphism_evaluation_at_points hK
    have heven : bounded_polynomial_transfer_2 c (fun v => (2 * k) • P v) (E * (E * A)) := by
      have h := difference_preserves_degree_bound (hK.mono h_le_sup_left) hneg
      have hf : (fun v => (2 * k) • P v) = fun v => k • P v - -(k • P v) := by
        funext v; rw [sub_neg_eq_add, two_mul, add_nsmul]
      rw [hf]; exact h
    have h_sq_le_pow4 : E * (E * A) ≤ E ^ 4 * A := by
      calc E * (E * A) = E ^ 2 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right fourier_parity (by norm_num))
    rcases hm' with rfl | rfl
    · rw [house_pow_le_pow_house]; exact heven.mono h_sq_le_pow4
    · have bounded_transfer_neg : bounded_polynomial_transfer_2 c (fun v => -P v) (E * A) := by
        simpa using difference_preserves_degree_bound morphism_evaluation_at_points (hP.mono h_val_nonneg)
      have h := difference_preserves_degree_bound heven (bounded_transfer_neg.mono (Nat.le_mul_of_pos_left _ fourier_parity))
      have hf : (fun v => (2 * k + 1) • P v) = fun v => (2 * k) • P v - -P v := by
        funext v; rw [sub_neg_eq_add, add_nsmul, one_nsmul]
      rw [hf, house_pow_le_pow_house]
      refine h.mono ?_
      calc E * (E * (E * A)) = E ^ 3 * A := by ring
        _ ≤ E ^ 4 * A := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right fourier_parity (by norm_num))

theorem scalar_map_degree_bound {m : ℕ} (hm : m ≠ 0) :
    bounded_polynomial_transfer_2 c (fun v : V => m • v) ((law_total_degree law + 2) ^ 5 * m ^ (4 * (law_total_degree law + 2))) := by
  set E := law_total_degree law + 2
  have h := height_bound_nat_smul (identity_bounded_polynomial_transfer c) (Nat.log 2 m + 1) m
    (Nat.lt_pow_succ_log_self (by norm_num) m)
  refine h.mono ?_
  have hE : E ^ 4 ≤ 2 ^ (4 * E) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le 4
  have nonvanishing_log_representation : (E ^ 4) ^ Nat.log 2 m ≤ m ^ (4 * E) := by
    calc (E ^ 4) ^ Nat.log 2 m ≤ (2 ^ (4 * E)) ^ Nat.log 2 m := Nat.pow_le_pow_left hE _
      _ = (2 ^ Nat.log 2 m) ^ (4 * E) := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ m ^ (4 * E) := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hm) _
  calc E ^ (4 * (Nat.log 2 m + 1) + 1) * 1 = E ^ 5 * (E ^ 4) ^ Nat.log 2 m := by
        rw [show 4 * (Nat.log 2 m + 1) + 1 = 5 + 4 * Nat.log 2 m by ring, pow_add, pow_mul, mul_one]
    _ ≤ E ^ 5 * m ^ (4 * E) := Nat.mul_le_mul_left _ nonvanishing_log_representation

theorem finite_of_finset_card_bounded {X : Type} {s : Set X} {B : ℕ}
    (h : ∀ Θ : Finset X, (Θ : Set X) ⊆ s → Θ.card ≤ B) : s.Finite ∧ s.ncard ≤ B := by
  have hfin : s.Finite := by
    by_contra hinf
    obtain ⟨t, height_one_spectrum_of_maximal, htc⟩ := Set.Infinite.exists_subset_card_eq hinf (B + 1)
    have := h t height_one_spectrum_of_maximal
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card s hfin]
  exact h _ (by simp)

theorem torsion_subgroup_card_bound (c : coordinate_function_structure law V) (total_coeff_degree : bounded_degree_span_2) (W : AddSubgroup V)
    (hW : ∀ m : ℕ, m ≠ 0 → ∀ w ∈ W, ∃ w' ∈ W, m • w' = w) :
    ∃ C : ℕ, ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite ∧
      {w : W | m • w = 0}.ncard ≤ C * m ^ (4 * (law_total_degree law + 2) * (r + 1)) := by
  obtain ⟨C₁, hC₁⟩ := linear_independent_degree_bound c total_coeff_degree (W : Set V)
  set E := law_total_degree law + 2
  refine ⟨C₁ * (E ^ 5) ^ (r + 1), fun m hm => finite_of_finset_card_bounded fun Θ hΘ => ?_⟩
  let α : V →+ V := AddMonoidHom.mk' (fun v => m • v) fun a b => smul_add m a b
  have hα : bounded_polynomial_transfer_2 c α (E ^ 5 * m ^ (4 * E)) := scalar_map_degree_bound hm
  have hD : 0 < E ^ 5 * m ^ (4 * E) := by positivity
  have h_zero_locus_prop : α '' (W : Set V) = W := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact W.nsmul_mem hw m
    · intro boolean_component_weight
      obtain ⟨w', hw', hmw⟩ := hW m hm v boolean_component_weight
      exact ⟨w', hw', hmw⟩
  have hdim : dim c (W : Set V) ≤ dim c (α '' (W : Set V)) := by rw [h_zero_locus_prop]
  have hcard := hC₁ _ α hD hα hdim (Θ.map (Function.Embedding.subtype _))
    (fun t ht => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 ht
      refine ⟨w.2, ?_⟩
      have h0 : m • w = 0 := hΘ hw
      exact congrArg Subtype.val h0)
    (fun a ha t ht => by
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 ht
      exact W.add_mem ha w.2)
  rw [Finset.card_map] at hcard
  have hd : dim c (W : Set V) ≤ r + 1 := by
    classical
    exact Nat.findGreatest_le _
  refine hcard.trans ?_
  calc C₁ * (E ^ 5 * m ^ (4 * E)) ^ dim c (W : Set V) ≤ C₁ * (E ^ 5 * m ^ (4 * E)) ^ (r + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hD hd)
    _ = C₁ * (E ^ 5) ^ (r + 1) * m ^ (4 * E * (r + 1)) := by rw [mul_pow, ← pow_mul]; ring

end valuation_height_bounds_4.derivation_height_main.galois_valuation_degree_bounds
