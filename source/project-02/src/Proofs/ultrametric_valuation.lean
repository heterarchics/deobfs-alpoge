import Proofs.hahn_series_algebra_map
import Proofs.germ_structure_implications

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem

open coefficient_bundle (pair_with_step_bound)
open root_continuation_monodromy (root_continuity_axiom puiseux_root_resolution)
open coefficient_bundle (pair_with_step_bound)
open root_continuation_monodromy (root_continuity_axiom puiseux_root_resolution)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace ultrametric_approximation_valuation

theorem valuation_power_ineq_iff {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {γ : Γ} (h0 : 0 < γ) (h1 : γ < 1)
    (m n : ℤ) : γ ^ m ≤ γ ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ h0 h1

theorem index_type_constructor {Γ ι : Type*} [LinearOrderedCommGroupWithZero Γ] [Fintype ι] [Nonempty ι] {γ : Γ}
    (h0 : 0 < γ) (h1 : γ < 1) (P : Finset (ℕ × ℤ)) (W : ℕ) (hw : ∀ p ∈ P, 0 < p.2 ∧ p.2 ∣ (W : ℤ))
    (c : ι → ℕ × ℤ → Γ) (kernel_nonzero : ∀ a, ∃ p ∈ P, c a p ≠ 0)
    (house_pow_le_pow_house : ∀ a p, c a p ≠ 0 → ∃ n : ℤ, c a p = (γ ^ n) ^ W) : ∃ e : ℤ,
    (∀ j : ℤ, (∀ a, ∃ p ∈ P, γ ^ (j * p.2) ≤ c a p) ↔ -e ≤ j) ∧
    (∃ a, ∀ p ∈ P, γ ^ (e * p.2) * c a p ≤ 1) ∧ ∀ a, ∃ p ∈ P, 1 ≤ γ ^ (e * p.2) * c a p := by
  have c_power_form : ∀ a p, ∃ n : ℤ, c a p ≠ 0 → c a p = (γ ^ n) ^ W := by
    intro a p
    by_cases h : c a p = 0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨n, hn⟩ := house_pow_le_pow_house a p h
      exact ⟨n, fun _ => hn⟩
  choose n hn using c_power_form
  set t : ι → ℕ × ℤ → ℤ := fun a p => n a p * ((W : ℤ) / p.2) with ht
  have key : ∀ a, ∀ p ∈ P, c a p ≠ 0 → c a p = γ ^ (t a p * p.2) := by
    intro a p hp hc
    rw [hn a p hc, ← zpow_natCast, ← zpow_mul]
    congr 1
    obtain ⟨hpos, hdvd⟩ := hw p hp
    rw [ht]
    simp only
    rw [mul_assoc, Int.ediv_mul_cancel hdvd]
  have exists_orthogonal_nilpotent_element : ∀ a, ∃ q ∈ P.filter (fun p => c a p ≠ 0), ∀ p ∈ P.filter (fun p => c a p ≠ 0),
      t a q ≤ t a p := by
    intro a
    obtain ⟨p, hp, hc⟩ := kernel_nonzero a
    exact Finset.exists_min_image _ (t a) ⟨p, Finset.mem_filter.2 ⟨hp, hc⟩⟩
  choose q hq aeval_eq_zero_2 using exists_orthogonal_nilpotent_element
  obtain ⟨a₀, -, ha₀⟩ :=
    Finset.exists_max_image Finset.univ (fun a => t a (q a)) Finset.univ_nonempty
  refine ⟨-t a₀ (q a₀), ?_, ?_, ?_⟩
  · intro j
    rw [neg_neg]
    constructor
    · intro h
      obtain ⟨p, hp, hle⟩ := h a₀
      have hc : c a₀ p ≠ 0 := by
        intro hc
        rw [hc] at hle
        exact (zpow_pos h0 _).ne' (le_antisymm hle zero_le)
      rw [key a₀ p hp hc, valuation_power_ineq_iff h0 h1] at hle
      have hpos := (hw p hp).1
      have := aeval_eq_zero_2 a₀ p (Finset.mem_filter.2 ⟨hp, hc⟩)
      have : t a₀ p ≤ j := le_of_mul_le_mul_right hle hpos
      omega
    · intro hj a
      obtain ⟨neg_j_tau_product, hqc⟩ := Finset.mem_filter.1 (hq a)
      refine ⟨q a, neg_j_tau_product, ?_⟩
      rw [key a (q a) neg_j_tau_product hqc, valuation_power_ineq_iff h0 h1]
      have hpos := (hw (q a) neg_j_tau_product).1
      have := ha₀ a (Finset.mem_univ _)
      exact mul_le_mul_of_nonneg_right (by omega) hpos.le
  · refine ⟨a₀, fun p hp => ?_⟩
    by_cases hc : c a₀ p = 0
    · rw [hc, mul_zero]
      exact zero_le
    · rw [key a₀ p hp hc, ← zpow_add₀ h0.ne', ← zpow_zero γ, valuation_power_ineq_iff h0 h1]
      have hpos := (hw p hp).1
      have := aeval_eq_zero_2 a₀ p (Finset.mem_filter.2 ⟨hp, hc⟩)
      rw [← add_mul]
      exact mul_nonneg (by omega) hpos.le
  · intro a
    obtain ⟨neg_j_tau_product, hqc⟩ := Finset.mem_filter.1 (hq a)
    refine ⟨q a, neg_j_tau_product, ?_⟩
    rw [key a (q a) neg_j_tau_product hqc, ← zpow_add₀ h0.ne', ← zpow_zero γ, valuation_power_ineq_iff h0 h1]
    have hpos := (hw (q a) neg_j_tau_product).1
    have := ha₀ a (Finset.mem_univ _)
    rw [← add_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by omega) hpos.le

theorem subset_of_sets_g_n (g : ℕ) : tail_index_range g ⊆ full_index_range g := by
  intro q hq
  simp only [tail_index_range, full_index_range, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hq ⊢
  omega

theorem elements_divide_small_g (g : ℕ) : ∀ q ∈ tail_index_range g, 0 < q.2 ∧ q.2 ∣ ((small g : ℕ) : ℤ) := by
  intro q hq
  simp only [tail_index_range, Finset.mem_product, Finset.mem_Icc] at hq
  obtain ⟨-, h1, h2⟩ := hq
  refine ⟨by omega, ?_⟩
  have hq : q.2 = ((q.2.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  rw [hq, Int.natCast_dvd_natCast, small]
  apply Nat.dvd_factorial (by omega)
  have : q.2.toNat ≤ (4 * g + 2) ^ 2 := by
    have h3 : ((q.2.toNat : ℕ) : ℤ) ≤ (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; omega
    exact_mod_cast h3
  exact this.trans (Nat.pow_le_pow_right (by omega) (by norm_num))

theorem valuation_of_power_product_ultrametric_approximation_valuation {K : Type} [Field K] (O : ValuationSubring K) (s : Kˣ) (j w : ℤ) :
    O.valuation (((s ^ j : Kˣ) : K) ^ w) = O.valuation (s : K) ^ (j * w) := by
  rw [map_zpow₀, Units.val_zpow_eq_zpow_val, map_zpow₀, zpow_mul]

end ultrametric_approximation_valuation

theorem ultrametric_approximation_valuation : differential_operator_implies_valuation_condition := by
  intro h_intro_11 g S₀ Q co cell hg hD K _ _ r C C' group_convolution_form existence_special_eigenvector group_action_jet_smoothness O s hs hyp
  obtain ⟨-, hr, hrange, hnz⟩ := h_intro_11 g S₀ Q co cell hg hD K r C C' group_convolution_form existence_special_eigenvector group_action_jet_smoothness
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have h0 : 0 < O.valuation (s : K) := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 s.ne_zero
  obtain ⟨e, h1, h2, h3⟩ := ultrametric_approximation_valuation.index_type_constructor h0 hs (tail_index_range g) (small g) (ultrametric_approximation_valuation.elements_divide_small_g g)
    (fun a p => O.valuation ((C' a).c p.1 p.2))
    (fun a => by
      obtain ⟨p, hp, hc⟩ := hnz a
      exact ⟨p, hp, (Valuation.ne_zero_iff _).2 hc⟩)
    (fun a p hc => by
      obtain ⟨n, hn⟩ := hyp a p.1 p.2 ((Valuation.ne_zero_iff _).1 hc)
      refine ⟨n, ?_⟩
      simp only [hn, Units.val_zpow_eq_zpow_val, map_zpow₀])
  refine ⟨e, fun j => ?_, ?_, fun a => ?_⟩
  · rw [← h1 j]
    constructor
    · intro hB a
      have hmem : (C' a).pad_with_one co ∈ Prod.snd '' Q.triple_from_pair (C.pad_with_one co) := hrange ▸ ⟨a, rfl⟩
      obtain ⟨z, hz, hz2⟩ := hmem
      obtain ⟨p, hp, hle⟩ := hB z hz
      refine ⟨co p, (hD.box.2.2 p).1 hp, ?_⟩
      rw [ultrametric_approximation_valuation.valuation_of_power_product_ultrametric_approximation_valuation, hD.box.2.1 p, hz2] at hle
      exact hle
    · intro hA z hz
      have hmem : z.2 ∈ Set.range (fun a => (C' a).pad_with_one co) := hrange ▸ ⟨z, hz, rfl⟩
      obtain ⟨a, ha⟩ := hmem
      obtain ⟨q, hq, hle⟩ := hA a
      have hq' : q ∈ Set.range co := by
        rw [hD.box.1]
        exact ultrametric_approximation_valuation.subset_of_sets_g_n g hq
      obtain ⟨p, rfl⟩ := hq'
      refine ⟨p, (hD.box.2.2 p).2 hq, ?_⟩
      rw [ultrametric_approximation_valuation.valuation_of_power_product_ultrametric_approximation_valuation, hD.box.2.1 p, ← ha]
      exact hle
  · obtain ⟨a, ha⟩ := h2
    refine ⟨a, fun p hp => ?_⟩
    rw [← ValuationSubring.valuation_le_one_iff, map_mul, ultrametric_approximation_valuation.valuation_of_power_product_ultrametric_approximation_valuation]
    exact ha p hp
  · obtain ⟨p, hp, h⟩ := h3 a
    exact ⟨p, hp, by rw [map_mul, ultrametric_approximation_valuation.valuation_of_power_product_ultrametric_approximation_valuation]; exact h⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem
