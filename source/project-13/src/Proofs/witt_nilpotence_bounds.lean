import Proofs.witt_vector_truncation_valuation
import Proofs.witt_vector_norm_levels
import Proofs.iterated_map_product_bound
import Proofs.witt_vector_filtration_6
import Proofs.valuation_filtration_chain
import Proofs.multidegree_valuation
import Proofs.witt_vector_weight_ideal
import Proofs.ring_predicate_closure
import Proofs.witt_vector_filtration_7
import Proofs.witt_vector_scaled_module
import Proofs.witt_valuation_submodule
import Proofs.valuation_filtration_monotone
import Proofs.witt_vector_ideal_weight

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2)

namespace witt_vector_power_index_bound

theorem index_upper_bound (p : ℕ) [Fact p.Prime] (m Γ : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι]
    (I : grid_index_type fun _ : ι => m + 1) : index p m Γ I ≤ Γ * ∑ l, level_weight p I l := by
  simp only [index, level_weight, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc I v * (p ^ v.1.2 * (Γ - 2 * v.1.2)) ≤ I v * (p ^ v.1.2 * Γ) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = Γ * (I v * p ^ v.1.2) := by ring

theorem graded_algebra_pow (f_is_additive : auxiliary_decomposition_data_height_bound_specialization.valuation_axioms_witt_vector_valuation_filtration_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (a : ℝ) (y : S)
    (hy : y ∈ witt_vector_weight_submodule p K n x a) : ∀ N : ℕ, y ^ N ∈ witt_vector_weight_submodule p K n x (N * a)
  | 0 => by simpa using (f_is_additive p K n η S x).2.1
  | N + 1 => by
    rw [pow_succ]
    have := (f_is_additive p K n η S x).2.2.1 _ _ _ _ (graded_algebra_pow f_is_additive p K n x a y hy N) hy
    convert this using 2
    push_cast; ring

theorem witt_vector_pow_zeroth_coeff {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (a : WittVector p S) :
    ∀ n : ℕ, (a ^ n).coeff 0 = a.coeff 0 ^ n
  | 0 => by simp
  | n + 1 => by rw [pow_succ, WittVector.mul_coeff_zero, witt_vector_pow_zeroth_coeff a n, pow_succ]

end witt_vector_power_index_bound

open witt_vector_power_index_bound

theorem witt_nilpotence_bound : witt_vector_power_index_bound := by
  intro f_is_additive dom G main_contradiction_circuit_complexity_encoding m D
  obtain ⟨e, he, multi_index_state_construction⟩ := main_contradiction_circuit_complexity_encoding m (D + 1)
  refine ⟨e, he, ?_⟩
  intro p _ W T θ B t g k K S η _ _ _ _ _ s r φ P ρ Q z w 𝔅 hc hG hk ideal_restriction_norm_bound
  have hs := hc.size
  have hp : G m (D + 1) < p := hG.trans_lt hc.g_lt_p
  have hgk : ((g + 1) * (g * (g + 1)) : ℕ) ≤ k := by
    refine le_trans ?_ hk
    calc (g + 1) * (g * (g + 1)) ≤ (g + 2) * ((g + 2) * (g + 2)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (g + 2) * ((g + 2) * (g + 2)) * (g + 2) := Nat.le_mul_of_pos_right _ (by omega)
      _ = (g + 2) ^ 4 := by ring
  have key := multi_index_state_construction p hp K S (Fin s ⊕ Fin r) Q z.x 𝔅 P.l₁ t hc.finite_field_main_approximation.1 hc.finite_field_main_approximation.2.1 fun I
      hI => by
    refine ideal_restriction_norm_bound I ?_
    rw [dom p m _ I, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      div_le_iff₀ (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m)] at hI
    have hsum : ∑ l, level_weight p I l ≤ ((s + r - 1) * (D + 1) + 1) * p ^ m := by exact_mod_cast hI
    have pm_intertwining : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    calc index p m (gamma_bound m D (s + r)) I
        ≤ gamma_bound m D (s + r) * (((s + r - 1) * (D + 1) + 1) * p ^ m) :=
          (index_upper_bound p m _ I).trans (Nat.mul_le_mul_left _ hsum)
      _ < (theta_prime_bound_witt_vector_valuation_filtration_3_3 m D (s + r) + 1) * p ^ m := by
          rw [theta_prime_bound_witt_vector_valuation_filtration_3_3, ← mul_assoc, add_mul, one_mul]; omega
  have lw := f_is_additive p K (m + 1) η S w
  constructor
  · intro f
    obtain ⟨hxs, hβ, -⟩ := hc.structure_property_gamma.2 f
    have le := f_is_additive p K (m + 1) _ S (P.indicator_map z none f)
    by_cases hpos : 0 ≤ (P.shape f).e P.l₁
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [witt_vector_pow_zeroth_coeff, ← pow_mul]
      have hxe : z.x P.l₁ = z.u (P.shape f).real ^ ((P.shape f).e P.l₁).toNat * z.u' f P.l₁ := by
        have h := (hxs P.l₁).1
        rwa [Int.toNat_eq_zero.2 (by omega), pow_zero, mul_one] at h
      have hW : (((P.shape f).e P.l₁).toNat : ℝ) ≤ W := by
        have := ((hc.lattice_invariant_bounds.2.2.2.1 f).1 P.l₁)
        exact_mod_cast (by omega : ((P.shape f).e P.l₁).toNat ≤ W)
      have poly_comb_height_bound : coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) (P.indicator_map z none f) ((W + 1 : ℕ) : ℝ)
          (WittVector.teichmuller p ((z.x P.l₁).coeff 0)) := by
        intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [WittVector.teichmuller_coeff_zero, hxe, WittVector.mul_coeff_zero, witt_vector_pow_zeroth_coeff]
          have hu : (z.u (P.shape f).real).coeff 0 ∈ witt_vector_weight_submodule p K (m + 1) (P.indicator_map z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl none))) 0 (Nat.succ_pos m)
          have hu' : (z.u' f P.l₁).coeff 0 ∈ witt_vector_weight_submodule p K (m + 1) (P.indicator_map z none f)
              ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
            le.2.2.2.1 (Sum.inl (Sum.inl (Sum.inl (some P.l₁)))) 0 (Nat.succ_pos m)
          refine le.1 ?_ (le.2.2.1 _ _ _ _ (graded_algebra_pow f_is_additive p K (m + 1) _ _ _ hu _) hu')
          have hc0 : (0 : ℝ) ≤ (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by positivity
          calc (((P.shape f).e P.l₁).toNat : ℝ) * ((1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)) +
                (1 : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1)
              = ((((P.shape f).e P.l₁).toNat : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) := by
                push_cast; ring
            _ ≤ ((W : ℝ) + 1) * ((p : ℝ) ^ (0 + 1) / p ^ (m + 1)) :=
                mul_le_mul_of_nonneg_right (by linarith) hc0
            _ = ((W + 1 : ℕ) : ℝ) * (p : ℝ) ^ (0 + 1) / p ^ (m + 1) := by push_cast; ring
        · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]
          exact zero_mem _
      have hA : witt_vector_weight_submodule p K (m + 1) (fun _ : Unit => WittVector.teichmuller p ((z.x P.l₁).coeff 0))
          ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤ witt_vector_weight_submodule p K (m + 1) (P.indicator_map z none f) (k : ℝ) :=
        (le.2.2.2.2.2.2.2 Unit _ (W + 1) _ fun _ => poly_comb_height_bound).trans (le.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : W + 1 ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      have hB : witt_vector_weight_submodule p K (m + 1) z.x ((G m (D + 1) * (t + 1) : ℕ) : ℝ) ≤
          witt_vector_weight_submodule p K (m + 1) w (k : ℝ) :=
        (lw.2.2.2.2.2.2.2 _ z.x g _ fun l => (hc.elements.1 l).1).trans (lw.1 (by
          exact_mod_cast (Nat.mul_le_mul (by omega : g ≤ g + 1)
            (Nat.mul_le_mul hG (by omega : t + 1 ≤ g + 1))).trans hgk))
      exact sup_le_sup (mul_le_mul' le_rfl hA) (mul_le_mul' le_rfl hB) key
    · rw [hβ]
      simp only [hpos, ↓reduceIte]
      rw [witt_vector_pow_zeroth_coeff, ← pow_mul]
      have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
          ((z.x P.l₁).coeff 0 ^ (e * p ^ m)))
        (le.1 (Nat.cast_nonneg k) le.2.1)
      rw [mul_one] at h
      exact Submodule.mem_sup_left h
  · obtain ⟨a', ha', opaque_X_property_from_group_data⟩ := (hc.units.1 P.l₁).2
    refine ⟨a'.coeff 0 ^ (e * p ^ m), ?_, ?_⟩
    · have h0 := graded_algebra_pow f_is_additive p K (m + 1) w _ _ (opaque_X_property_from_group_data 0 (Nat.succ_pos m)) (e * p ^ m)
      refine lw.1 ?_ h0
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) =
          (e * g : ℕ) := by
        push_cast; field_simp; ring
      rw [this]
      exact_mod_cast (Nat.mul_le_mul (he.trans hG) le_rfl).trans
          (le_trans (Nat.mul_le_mul (by omega) (Nat.le_mul_of_pos_right _ (by omega))) hgk)
    · rw [← mul_pow, ← WittVector.mul_coeff_zero, ha']
      simp

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V bounded_height_framework.V.four_distinct_indices
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial witt_vector_eval_hom)
open bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization (witt_vector_weight_submodule coeff_bound_witt_vector_valuation_filtration_2 valuation_axioms_witt_vector_valuation_filtration_2)
open bounded_height_framework.witt_vector_valuation_filtration.witt_vector_norm_level_sets

namespace power_bound_inequalities_2

theorem nat_exponent_bound_transitivity {x g c k : ℕ} (h : x ≤ (g + 2) ^ c) (hc : c ≤ 100) (hk : (g + 2) ^ 100 ≤ k) :
    x ≤ k :=
  h.trans ((Nat.pow_le_pow_right (by omega) hc).trans hk)

theorem cubic_sum_bound_by_sixth_power {m D n g : ℕ} (hm : m ≤ g) (hn : n ≤ g) (hD : D + 1 ≤ g) :
    m + gamma_bound m D n + theta_prime_bound_witt_vector_valuation_filtration_3_3 m D n + (g + 1) ^ 3 ≤ (g + 2) ^ 6 := by
  unfold theta_prime_bound_witt_vector_valuation_filtration_3_3 gamma_bound
  have ha : (n - 1) * (D + 1) + 1 ≤ g * g + 1 := by
    have := Nat.mul_le_mul ((Nat.sub_le n 1).trans hn) hD
    omega
  have hΓ : 2 * m * ((n - 1) * (D + 1) + 3) + 2 ≤ 2 * g * (g * g + 3) + 2 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hm)
        (show (n - 1) * (D + 1) + 3 ≤ g * g + 3 by omega)
    omega
  have hΘ := Nat.mul_le_mul hΓ ha
  have key : g + (2 * g * (g * g + 3) + 2) + (2 * g * (g * g + 3) + 2) * (g * g + 1) + (g + 1) ^ 3 ≤
      (g + 2) ^ 6 := by
    ring_nf
    nlinarith [Nat.zero_le (g ^ 6), Nat.zero_le (g ^ 5), Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3),
      Nat.zero_le (g ^ 2)]
  omega

theorem g_upper_bound {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : 2 * g + w + 2 ≤ (g + 2) ^ 7 := by
  have h1 : g + 2 ≤ (g + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h2 : (g + 2) ^ 7 = (g + 2) ^ 6 * (g + 2) := pow_succ _ _
  nlinarith

theorem valuation_bound_by_height {m s r D L : ℕ} (hs : 1 ≤ s) (hL : L ≤ s + 1) :
    (theta_prime_bound_witt_vector_valuation_filtration_3_3 m D (s + r) + 1) * L + 1 ≤ 10 * (m + 1) * ((s + r + 1) * (D + 2)) ^ 3 := by
  unfold theta_prime_bound_witt_vector_valuation_filtration_3_3 gamma_bound
  set X := (s + r + 1) * (D + 2) with hX
  set a := (s + r - 1) * (D + 1) + 1 with ha
  have hX1 : s + 1 ≤ X := by nlinarith
  have hva : a + 2 ≤ X := by
    have h1 : (s + r - 1) * (D + 1) + (s + r - 1) + 2 * (D + 2) = (s + r + 1) * (D + 2) := by
      obtain ⟨q, hq⟩ : ∃ q, s + r = q + 1 := ⟨s + r - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      ring
    omega
  have hΓ : 2 * m * (a + 2) + 2 ≤ 2 * (m + 1) * X := by nlinarith
  have hΘ : (2 * m * (a + 2) + 2) * a + 1 ≤ 2 * (m + 1) * X * X := by
    have := Nat.mul_le_mul hΓ (show a ≤ X - 1 by omega)
    have hX2 : 2 * (m + 1) * X * (X - 1) + 1 ≤ 2 * (m + 1) * X * X := by
      obtain ⟨q, hq⟩ : ∃ q, X = q + 1 := ⟨X - 1, by omega⟩
      rw [hq, Nat.add_sub_cancel]
      nlinarith
    omega
  have e : 2 * m * ((s + r - 1) * (D + 1) + 3) + 2 = 2 * m * (a + 2) + 2 := by rw [ha]
  rw [e]
  have hL' : L ≤ X := by omega
  calc ((2 * m * (a + 2) + 2) * a + 1) * L + 1 ≤ 2 * (m + 1) * X * X * X + X := by
        have := Nat.mul_le_mul hΘ hL'
        omega
    _ ≤ 10 * (m + 1) * X ^ 3 := by
        have : X ≤ X ^ 3 := Nat.le_self_pow (by norm_num) X
        nlinarith

theorem lower_bound_power_bound_inequalities_3 (m D n : ℕ) : 2 * m + 2 ≤ gamma_bound m D n := by
  unfold gamma_bound
  have := Nat.mul_le_mul_left (2 * m) (show 1 ≤ (n - 1) * (D + 1) + 3 by omega)
  omega

theorem product_bound_pow_four {g n d : ℕ} (hn : n ≤ g) (hd : d ≤ g) : 2 * g * (n * d) ≤ (g + 2) ^ 4 := by
  have h1 : 2 * g * (n * d) ≤ 2 * g * (g * g) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hd)
  have h2 : g * g * g ≤ (g + 2) ^ 3 :=
    calc g * g * g = g ^ 3 := by ring
      _ ≤ (g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h3 : (g + 2) ^ 4 = (g + 2) ^ 3 * (g + 2) := pow_succ _ _
  have h4 := Nat.mul_le_mul_left ((g + 2) ^ 3) (show 2 ≤ g + 2 by omega)
  have e : 2 * g * (g * g) = 2 * (g * g * g) := by ring
  linarith

theorem product_bound_pow_two {e g : ℕ} (he : e ≤ g) : e * g ≤ (g + 2) ^ 2 := by nlinarith

theorem power_sum_bound_by_high_power {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (g + w + 2) ^ 5 + (g + 2) ^ 4 ≤
    (g + 2) ^ 36 := by
  have h5 : (g + w + 2) ^ 5 ≤ ((g + 2) ^ 7) ^ 5 :=
      Nat.pow_le_pow_left (by have := g_upper_bound hw; omega) 5
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 35 := Nat.pow_le_pow_right (by omega) (by norm_num)
  rw [← pow_mul] at h5
  have h_radical_pos : (g + 2) ^ 36 = (g + 2) ^ 35 * (g + 2) := pow_succ _ _
  have h2 := Nat.mul_le_mul_left ((g + 2) ^ 35) (show 2 ≤ g + 2 by omega)
  norm_num at h5
  linarith

theorem power_bound_pow_seventyseven {g w : ℕ} (hw : w ≤ (g + 2) ^ 6) : (2 * g + w + 2) ^ 11 ≤ (g + 2) ^ 77 := by
  have h := Nat.pow_le_pow_left (g_upper_bound hw) 11
  rwa [← pow_mul] at h

def index_option_from_mod (s L Θ a : ℕ) : Option (Fin (s + 1)) :=
  if a < (Θ + 1) * L then some ⟨s - a % L, by omega⟩ else none

def filtration_step_set {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T Θ L e : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (P : elimination_data_witt_vector_valuation_filtration_3 s r φ) (z : elimination_variables s r φ (WittVector p S))
        (Q : witt_mv_polynomial K (m + 1) (Fin s ⊕ Fin r)) (a : ℕ) :
    Set S :=
  if a < (Θ + 1) * L then sandwich_submodule p m Γ T (a / L) (s - a % L) P z Q else
      {(z.x P.l₁).coeff 0 ^ (e * p ^ m)}

theorem filtration_step_in_span {s r : ℕ} {φ : Type} {p : ℕ} [Fact p.Prime] {m Γ T Θ L e : ℕ} {K S : Type}
    [Field K]
    [CommRing S] [Algebra K S] {P : elimination_data_witt_vector_valuation_filtration_3 s r φ} {z : elimination_variables s r φ (WittVector p S)}
    {Q : witt_mv_polynomial K (m + 1) (Fin s ⊕ Fin r)}
    {a θ' j : ℕ} (hθ : θ' ≤ Θ) (hjs : j ≤ s) (h_s_lt_j_plus_l : s < j + L) (ha : θ' * L + (s - j) < a) :
    sandwich_submodule p m Γ T θ' j P z Q ⊆
      (Submodule.span K (⋃ b < a, filtration_step_set p m Γ T Θ L e P z Q b) : Set S) := by
  have hL : 0 < L := by omega
  have hlt : s - j < L := by omega
  have hc : s - j + θ' * L < (Θ + 1) * L := by nlinarith
  have log_height_division_bound : (s - j + θ' * L) / L = θ' := by
    rw [Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hlt, zero_add]
  have infimum_related_value : (s - j + θ' * L) % L = s - j := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  intro y hy
  refine Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨s - j + θ' * L, by omega, ?_⟩)
  unfold filtration_step_set
  simp only [hc, ↓reduceIte, log_height_division_bound, infimum_related_value, Nat.sub_sub_self hjs]
  exact hy

section Spaces
variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CharP K p] [CommRing S] [Algebra K S]

omit [CharP K p] in
theorem witt_poly_ideal_monotone (h_intro_11 : finsupp_domain_reindex) {s r m k k' : ℕ} {φ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : elimination_variables s r φ (WittVector p S))
    (h : k ≤ k') :
    rank_submodule p m k ρ z ≤ rank_submodule p m k' ρ z := by
  unfold rank_submodule
  exact h_intro_11 p K S (Fin r × Option (Fin s)) (Fin r × Option (Fin s)) (m + 1) k k'
    (kernel_eval_map (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z) id h

theorem chain_antitone (hL : valuation_axioms_witt_vector_valuation_filtration_2) (h_intro_11 : finsupp_domain_reindex) {s r m c k k' : ℕ} {φ η ξ : Type}
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : elimination_variables s r φ (WittVector p S))
    (w : η → WittVector p S) (y : ξ → WittVector p S) (b : S) (𝔄 : Submodule K S) (hc : c ≤ k)
    (hk : k' ≤ k) :
    Submodule.span K {b} * witt_vector_weight_submodule p K (m + 1) y c ⊔ (𝔄 ⊔ rank_submodule p m k' ρ z) * witt_vector_weight_submodule p K
        (m + 1) w c ≤
      Submodule.span K {b} * witt_vector_weight_submodule p K (m + 1) y k ⊔ (𝔄 ⊔ rank_submodule p m k ρ z) * witt_vector_weight_submodule p K
          (m + 1) w k :=
  sup_le_sup (mul_le_mul' le_rfl (set_monotone_in_radius_gauss_norm_submodule hL _ (by exact_mod_cast hc)))
    (mul_le_mul' (sup_le_sup_left (witt_poly_ideal_monotone h_intro_11 ρ z hk) _)
        (set_monotone_in_radius_gauss_norm_submodule hL w (by exact_mod_cast hc)))

theorem submodule_product_bound_extended (hL : valuation_axioms_witt_vector_valuation_filtration_2) {n h_witness_16 c₄ k : ℕ} {η ξ : Type} (w : η → WittVector p S)
    (y : ξ → WittVector p S)
    (b : S) (𝔄 𝓡 : Submodule K S) (hc : h_witness_16 + c₄ ≤ k) :
    Submodule.span K {b} * witt_vector_weight_submodule p K n y c₄ ⊔ 𝔄 * witt_vector_weight_submodule p K n w h_witness_16 * witt_vector_weight_submodule p K n w c₄ ≤
      Submodule.span K {b} * witt_vector_weight_submodule p K n y k ⊔ (𝔄 ⊔ 𝓡) * witt_vector_weight_submodule p K n w k := by
  refine sup_le_sup (mul_le_mul' le_rfl (set_monotone_in_radius_gauss_norm_submodule hL _
      (by exact_mod_cast (show c₄ ≤ k by omega)))) ?_
  rw [mul_assoc]
  refine mul_le_mul' le_sup_left (Submodule.mul_le.mpr fun y hy y' hy' => ?_)
  exact set_monotone_in_radius_gauss_norm_submodule hL w (show (h_witness_16 : ℝ) + c₄ ≤ k by exact_mod_cast hc)
      (level_set_mul hL w hy hy')

end Spaces

end power_bound_inequalities_2

theorem implication_chain_f_result : power_bound_inequalities_2 := by
  intro h_intro_39 hL h_intro_15 analytic_bound h_intro_11 _ matrix_reduction_2 h_intro_var_3 G h_param_7 m D
  obtain ⟨e, he, hE⟩ := h_param_7 m D
  refine ⟨e, he, fun s r W T θ B t g φ P hN h_d_in_adjoin hB hg => ?_⟩
  have hj₁ : 1 ≤ P.j₁ := hN.1
  have hjs : P.j₁ ≤ s := hN.2.1
  set Γ := gamma_bound m D (s + r)
  set Θ := theta_prime_bound_witt_vector_valuation_filtration_3_3 m D (s + r)
  set L := s + 1 - P.j₁
  have l_pos : 0 < L := by omega
  refine ⟨(Θ + 1) * L + 1, power_bound_inequalities_2.valuation_bound_by_height (by omega) (by omega),
      power_bound_inequalities_2.index_option_from_mod s L Θ, ?_, ?_⟩
  · intro a j h
    unfold power_bound_inequalities_2.index_option_from_mod at h
    split_ifs at h with ha
    cases h
    have := Nat.mod_lt a l_pos
    simp only
    omega
  intro p _ hp K S η _ _ _ _ _ ρ Q z w hρ h_intro_31 h_assumption h_witt_matrix h_main_hypothesis_3 h_intro_28 h_extra_17 h_bound_39 k hk
  have hC : P.witt_setup_data p m D W T θ B e t g K S η ρ Q z w :=
    ⟨hN, h_d_in_adjoin, hB, by omega, hp, hρ, h_intro_31, h_assumption, h_witt_matrix, h_main_hypothesis_3, h_intro_28, h_extra_17, h_bound_39⟩
  have h_poly_comb_prop : ∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w g (z.x l) ∧ ∀ ceil_t_pow,
      coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w g (z.ν l ceil_t_pow) := h_bound_39.1
  obtain ⟨-, total_coeff_degree, -⟩ := h_intro_31
  set kw := m + Γ + Θ + (g + 1) ^ 3 with h_nk_plus_k_bound
  have kw_power_bound : kw ≤ (g + 2) ^ 6 := power_bound_inequalities_2.cubic_sum_bound_by_sixth_power (by omega) (by omega) (by omega)
  have power_lower_bound : 2 * m + 2 ≤ Γ := power_bound_inequalities_2.lower_bound_power_bound_inequalities_3 m D (s + r)
  set gen := power_bound_inequalities_2.filtration_step_set p m Γ T Θ L e P z Q with hgen
  set j_extended_combined_conditions := witt_vector_weight_submodule p K (m + 1) w ((g + kw + 2) ^ 5 : ℕ)
  have h_last_component_2 : ∀ a lattice_height_bound, lattice_height_bound ≤ Θ → lattice_height_bound * L + (s - P.j₁) < a →
      main_arithmetic_geometry_results p m Γ (lattice_height_bound + 1) z.x Q (Submodule.span K (⋃ b < a, gen b) * j_extended_combined_conditions) := fun a lattice_height_bound hθ hlt =>
    h_intro_var_3 p m D W T θ B e t g Γ lattice_height_bound kw K S η s r φ P ρ Q z w _ hC rfl hθ (by omega)
      (power_bound_inequalities_2.filtration_step_in_span hθ hjs (by omega) hlt)
  have house_one_le_one_house_function_and_theta_polynomials : (1 : S) ∈ witt_vector_weight_submodule p K (m + 1) w k :=
    set_monotone_in_radius_gauss_norm_submodule hL w (Nat.cast_nonneg k) (hL p K (m + 1) η S w).2.1
  have hQ := h_intro_15 p m K _ Q ((s + r) * (D + 1)) fun b hb =>
    calc ∑ l, level_weight p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => total_coeff_degree b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hcols : ∀ j l ceil_t_pow, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w (2 * g : ℕ) (P.scaled_matrix_column_entry z j l ceil_t_pow) := by
    intro j l ceil_t_pow
    have hf : coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w g (P.param_matrix z j l ceil_t_pow) := by
      unfold elimination_data_witt_vector_valuation_filtration_3.param_matrix
      split_ifs
      · exact (h_poly_comb_prop l).2 _
      · exact predicate_holds_for_one hL w g
      · exact predicate_holds_at_zero_witt_vector_predicate_closure hL w g
    rw [two_mul]
    exact witt_vector_approximation_mul hL w (h_poly_comb_prop l).1 hf
  have h_submodule_incl : ∀ θ' j, sandwich_submodule p m Γ T θ' j P z Q ⊆ (witt_vector_weight_submodule p K (m + 1) w k : Set S) := by
    rintro θ' j _ ⟨I, -, -, rfl⟩
    have hx : ∀ l, coeff_bound_witt_vector_valuation_filtration_2 p K (m + 1) w (2 * g : ℕ) (z.x l) := fun l =>
      predicate_monotone_real_bound hL w (by exact_mod_cast (show g ≤ 2 * g by omega)) (h_poly_comb_prop l).1
    refine set_monotone_in_radius_gauss_norm_submodule hL w ?_ (analytic_bound p m (2 * g) ((s + r) * (D + 1)) K S _ _ η z.x
        (P.scaled_matrix_column_entry z j) w Q I hQ hx
      fun l ceil_t_pow => hcols j l ceil_t_pow)
    exact_mod_cast power_bound_inequalities_2.nat_exponent_bound_transitivity
        (power_bound_inequalities_2.product_bound_pow_four (by omega) (by omega)) (by norm_num) hk
  have house_pow_le_pow_house : (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ witt_vector_weight_submodule p K (m + 1) w k := by
    have h0 := level_set_pow hL w ((h_poly_comb_prop P.l₁).1 0 (by omega)) (e * p ^ m)
    refine set_monotone_in_radius_gauss_norm_submodule hL w ?_ h0
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e1 : ((e * p ^ m : ℕ) : ℝ) * ((g : ℝ) * (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1)) =
        ((e * g : ℕ) : ℝ) := by
      push_cast
      field_simp
      ring
    rw [e1]
    exact_mod_cast power_bound_inequalities_2.nat_exponent_bound_transitivity (power_bound_inequalities_2.product_bound_pow_two (by omega))
        (by norm_num) hk
  have conjecture_main_2 : (g + kw + 2) ^ 5 + (g + 2) ^ 4 ≤ k :=
    power_bound_inequalities_2.nat_exponent_bound_transitivity (power_bound_inequalities_2.power_sum_bound_by_high_power kw_power_bound) (by norm_num) hk
  refine h_intro_39 K S φ (witt_vector_weight_submodule p K (m + 1) w k) (rank_submodule p m k ρ z) _ _ gen house_one_le_one_house_function_and_theta_polynomials ?_ ?_
  · intro a ha y hy
    by_cases h_a_le_l : a < (Θ + 1) * L
    · have hy' : y ∈ sandwich_submodule p m Γ T (a / L) (s - a % L) P z Q := by
        simpa only [hgen, power_bound_inequalities_2.filtration_step_set, h_a_le_l, ↓reduceIte] using hy
      refine ⟨h_submodule_incl _ _ hy', fun f => ?_⟩
      have infimum_related_value := Nat.mod_lt a l_pos
      have hθ : a / L ≤ Θ := Nat.lt_succ_iff.mp
          (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h_a_le_l))
      have hdm : a / L * L + a % L = a := Nat.div_add_mod' a L
      have weighted_monomial_function : power_bound_inequalities_2.index_option_from_mod s L Θ a = some ⟨s - a % L, by omega⟩ := by
        simp [power_bound_inequalities_2.index_option_from_mod, h_a_le_l]
      have main_arith_result_3 : main_arithmetic_geometry_results p m Γ (a / L) z.x Q (Submodule.span K (⋃ b < a, gen b) * j_extended_combined_conditions) := by
        obtain ⟨q, hq⟩ : ∃ q, a / L = q := ⟨_, rfl⟩
        rw [hq] at hdm hθ ⊢
        rcases q with _ | q
        · intro I hI
          rw [zero_mul] at hI
          exact absurd hI (Nat.not_lt_zero _)
        · rw [Nat.succ_mul] at hdm
          exact h_last_component_2 a q (by omega) (by omega)
      have hst := matrix_reduction_2 p m D W T θ B e t g Γ (a / L) kw K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)) ⟨s - a % L, by omega⟩ f hC power_lower_bound
        (by rw [h_nk_plus_k_bound]; exact Nat.add_le_add_right (Nat.add_le_add_left hθ _) _) main_arith_result_3
        (by simp only; omega)
        (fun j' hj' h_j_prime_cond => by
          simp only at hj'
          exact power_bound_inequalities_2.filtration_step_in_span hθ h_j_prime_cond (by omega) (by omega)) hy'
      have h_pow_bound_9 : (2 * g + kw + 2) ^ 11 ≤ k :=
        power_bound_inequalities_2.nat_exponent_bound_transitivity (power_bound_inequalities_2.power_bound_pow_seventyseven kw_power_bound) (by norm_num) hk
      show y ∈ Submodule.span K {(z.β (power_bound_inequalities_2.index_option_from_mod s L Θ a) f).coeff 0 ^ p ^ m} *
          witt_vector_weight_submodule p K (m + 1) (P.indicator_map z (power_bound_inequalities_2.index_option_from_mod s L Θ a) f) k ⊔ _
      rw [weighted_monomial_function]
      exact power_bound_inequalities_2.chain_antitone hL h_intro_11 ρ z w _ _ _ h_pow_bound_9
        (power_bound_inequalities_2.nat_exponent_bound_transitivity kw_power_bound (by norm_num) hk) hst
    · have h_a_eq_theta_plus_one : a = (Θ + 1) * L := by omega
      have hy' : y = (z.x P.l₁).coeff 0 ^   (e * p ^ m) := by
        simpa only [hgen, power_bound_inequalities_2.filtration_step_set,  h_a_le_l, ↓reduceIte, Set.mem_singleton_iff]
            using hy
      subst hy'
      refine ⟨house_pow_le_pow_house, fun f => ?_⟩
      have weighted_monomial_function : power_bound_inequalities_2.index_option_from_mod s      L Θ a = none := by simp [power_bound_inequalities_2.index_option_from_mod, h_a_le_l]
      obtain ⟨h1, -⟩ := hE p W T θ B t g    ((g + 2) ^ 4) K S η s r φ P ρ Q z w
        (Submodule.span K (⋃ b < a, gen b)  * j_extended_combined_conditions) hC (by omega) le_rfl
        (h_last_component_2 a Θ le_rfl (by rw [h_a_eq_theta_plus_one, Nat.succ_mul]; omega))
      show _ ∈ Submodule.span K {(z.β (power_bound_inequalities_2.index_option_from_mod s L Θ a) f).coeff 0 ^ p ^ m} *
          witt_vector_weight_submodule p K (m + 1) (P.indicator_map z  (power_bound_inequalities_2.index_option_from_mod s L Θ a) f) k ⊔ _
      rw [weighted_monomial_function]
      exact power_bound_inequalities_2.submodule_product_bound_extended hL w _          _ _ _ conjecture_main_2 (h1 f)
  · obtain ⟨-, y, hy, hxy⟩ := hE p W T θ B t g ((g + 2) ^ 4) K S η s r φ P ρ Q z w
      (Submodule.span K (⋃ b < (Θ + 1) * L + 1, gen b) * j_extended_combined_conditions) hC (by omega) le_rfl
      (h_last_component_2 _ Θ le_rfl (by rw [Nat.succ_mul]; omega))
    rw [← hxy]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.subset_span ?_))
        (set_monotone_in_radius_gauss_norm_submodule hL w ?_ hy)
    · refine Set.mem_iUnion₂.mpr ⟨(Θ + 1) * L, by omega, ?_⟩
      simp only [hgen, power_bound_inequalities_2.filtration_step_set, lt_irrefl, ↓reduceIte, Set.mem_singleton_iff]
    · exact_mod_cast power_bound_inequalities_2.nat_exponent_bound_transitivity le_rfl (by norm_num) hk

end bounded_height_framework.witt_vector_valuation_filtration

end

namespace bounded_height_framework.witt_vector_valuation_filtration

theorem growth_bound_from_coefficient_divisibility : main_theorem_implication_chain_1_witt_vector_valuation_filtration_3 :=
  main_result_with_many_hypotheses_witt_vector_valuation_filtration_3 base_instance witt_vector_monotone_threshold_holds shift_equals_opaque_transform main_result_4 support_bound_membership_instance
      alias_of_sum_eq_finsupp_weight monotone_in_k_prop_witt_vector_valuation_filtration_3_3 coeff_membership_via_weight_bound module_instance_witt_vector_valuation_filtration_3_3 base_case_coefficient_membership_witt_vector_valuation_filtration_3_3 implication_chain_a_transformed_coefficient main_result_37
          main_result_witt_module main_theorem_part5 witt_norm_bound_implication_chain main_theorem_assembly_witt_vector_valuation_filtration_3 main_theorem_holds_3 witt_nilpotence_bound
              implication_chain_f_result

end bounded_height_framework.witt_vector_valuation_filtration
