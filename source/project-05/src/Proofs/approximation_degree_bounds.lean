module
public import Proofs.bounded_polynomial_transfer

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.torsion_annihilator_degree_bounds
open MvPolynomial bounded_polynomial_transfer

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ}
  {V : Type} [AddCommGroup V]
  (c : coordinate_function_structure law V)

variable {c}

private theorem difference_preserves_degree_bound {α β : V → V} {D : ℕ} (hα : bounded_polynomial_transfer_2 c α D)
    (hβ : bounded_polynomial_transfer_2 c β D) :
    bounded_polynomial_transfer_2 c (fun v => α v - β v) ((law_total_degree law + 2) * D) := by
  simpa using hα.sub_2 hβ

private theorem zero_map_degree_bound_galois_valuation_degree_bounds {P : V → V} {d : ℕ} (hP : bounded_polynomial_transfer_2 c P d) :
    bounded_polynomial_transfer_2 c (fun _ => 0) ((law_total_degree law + 2) * d) := by
  simpa using difference_preserves_degree_bound hP hP

private theorem height_bound_nat_smul {P : V → V} {d : ℕ} (hP : bounded_polynomial_transfer_2 c P d) :
    ∀ t m : ℕ, m < 2 ^ t →
      bounded_polynomial_transfer_2 c (fun v => m • P v) ((law_total_degree law + 2) ^ (4 * t + 1) * d) := by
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
    have hneg : bounded_polynomial_transfer_2 c (fun v => -(k • P v)) (E * A) := by
      simpa using difference_preserves_degree_bound morphism_evaluation_at_points hK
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

private theorem height_bound_int_smul {P : V → V} {d : ℕ} (hP : bounded_polynomial_transfer_2 c P d) {s : ℕ}
    {a : ℤ} (ha : |a| < 2 ^ s) :
    bounded_polynomial_transfer_2 c (fun v => a • P v) ((law_total_degree law + 2) ^ (4 * s + 2) * d) := by
  have fourier_parity : 0 < law_total_degree law + 2 := by omega
  have house_pow_le_pow_house : (law_total_degree law + 2) ^ (4 * s + 2) * d =
      (law_total_degree law + 2) * ((law_total_degree law + 2) ^ (4 * s + 1) * d) := by
    ring
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := height_bound_nat_smul hP s m hm
    simp only [natCast_zsmul]
    rw [house_pow_le_pow_house]
    exact h.mono (Nat.le_mul_of_pos_left _ fourier_parity)
  · have hm : m < 2 ^ s := by
      have h0 : (m : ℤ) < 2 ^ s := by simpa using ha
      exact_mod_cast h0
    have h := height_bound_nat_smul hP s m hm
    have morphism_evaluation_at_points := (zero_map_degree_bound_galois_valuation_degree_bounds hP).mono (Nat.mul_le_mul_right d
      (show law_total_degree law + 2 ≤ (law_total_degree law + 2) ^ (4 * s + 1) by
        simpa using Nat.pow_le_pow_right fourier_parity (show 1 ≤ 4 * s + 1 by omega)))
    rw [house_pow_le_pow_house]
    simpa using difference_preserves_degree_bound morphism_evaluation_at_points h

private theorem height_bound_finite_sum {f : ℕ → V → V} {D : ℕ} :
    ∀ n, (∀ i ≤ n, bounded_polynomial_transfer_2 c (f i) D) →
      bounded_polynomial_transfer_2 c (fun v => ∑ i ∈ Finset.range (n + 1), f i v)
        ((law_total_degree law + 2) ^ (3 * n) * D) := by
  set E := law_total_degree law + 2
  have fourier_parity : 0 < E := by omega
  intro n
  induction n with
  | zero => intro hf; simpa using hf 0 le_rfl
  | succ n ih =>
    intro hf
    have hS := ih fun i hi => hf i (by omega)
    have morphism_evaluation_at_points := zero_map_degree_bound_galois_valuation_degree_bounds (hf 0 (by omega))
    have hneg : bounded_polynomial_transfer_2 c (fun v => -f (n + 1) v) (E * (E * D)) := by
      simpa using
        difference_preserves_degree_bound morphism_evaluation_at_points ((hf (n + 1) le_rfl).mono (Nat.le_mul_of_pos_left D fourier_parity))
    have hB1 : E ^ (3 * n) * D ≤ E ^ (3 * n + 2) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right fourier_parity (by omega))
    have etale_lifting_3 : E * (E * D) ≤ E ^ (3 * n + 2) * D := by
      calc E * (E * D) = E ^ 2 * D := by ring
        _ ≤ E ^ (3 * n + 2) * D := Nat.mul_le_mul_right D (Nat.pow_le_pow_right fourier_parity (by omega))
    have h := difference_preserves_degree_bound (hS.mono hB1) (hneg.mono etale_lifting_3)
    have hf' : (fun v => ∑ i ∈ Finset.range (n + 1 + 1), f i v) =
        fun v => ∑ i ∈ Finset.range (n + 1), f i v - -f (n + 1) v := by
      funext v; rw [Finset.sum_range_succ, sub_neg_eq_add]
    rw [hf']
    refine h.mono (le_of_eq ?_)
    rw [show 3 * (n + 1) = 3 * n + 2 + 1 by ring, pow_succ]
    ring

variable (c)

theorem polynomial_aeval_approximation {q : ℕ} (hq : 1 ≤ q) (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (K s : ℕ) (φ : Polynomial ℤ)
    (hK : φ.natDegree ≤ K)
    (h_deg : ∀ i, |φ.coeff i| < 2 ^ s) :
    bounded_polynomial_transfer_2 c ⇑(Polynomial.aeval π φ)
      ((law_total_degree law + 2) ^ (3 * K + 2) * q ^ K * ((law_total_degree law + 2) ^ 4) ^ s) := by
  have hQ : 0 < q := hq
  have log_height_bound : ∀ i ≤ K, bounded_polynomial_transfer_2 c (fun v => φ.coeff i • (π ^ i) v)
      ((law_total_degree law + 2) ^ (4 * s + 2) * q ^ K) := fun i hi =>
    height_bound_int_smul ((endomorphism_power_preserves_height_bound c π hπ i).mono (Nat.pow_le_pow_right hQ hi))
      (h_deg i)
  have hsum := height_bound_finite_sum (f := fun i v => φ.coeff i • (π ^ i) v) K log_height_bound
  have h_sum_elim_eq_2 : ⇑(Polynomial.aeval π φ) =
      fun v => ∑ i ∈ Finset.range (K + 1), φ.coeff i • (π ^ i) v := by
    funext v
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hK)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [h_sum_elim_eq_2]
  refine hsum.mono (le_of_eq ?_)
  generalize law_total_degree law + 2 = E
  rw [← pow_mul]
  ring

end valuation_height_bounds_4.derivation_height_main.torsion_annihilator_degree_bounds
