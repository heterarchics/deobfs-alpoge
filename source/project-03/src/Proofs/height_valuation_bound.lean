module

public import Proofs.torsion_height_sign_consistency
import Proofs.log_height_subadditivity
import Proofs.height_normalization
import Proofs.height_power_multiplicativity
import Proofs.height_subadditivity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {K : Type} [Field K] [NumberField K]

private lemma log_height_single_element_power_rule (a : K) (i : ℕ) : log_height_single_element (a ^ i) = i * log_height_single_element a := by
  have h := height_power_multiplicativity_from_normalization height_normalization_conjecture_theorem K a (i : ℤ)
  rw [zpow_natCast] at h
  rw [h]
  simp

private lemma valuation_mul_pow_bound {hβ hγ L r : ℕ} (b c : K) (hb : log_height_single_element b ≤ hβ)
    (hc : log_height_single_element c ≤ hγ) (hr : r ≤ L) :
    log_height_single_element (c * b ^ r) ≤ (hγ : ℝ) + L * hβ := by
  have hmul := (height_subadditivity_from_normalization height_normalization_conjecture_theorem K c (b ^ r)).1
  rw [log_height_single_element_power_rule] at hmul
  have corollary_Q : 0 ≤ log_height_single_element b := (height_axioms_height_and_lattice_definitions_2 K).2.2.1 b
  have h_r_in_l : (r : ℝ) ≤ L := by exact_mod_cast hr
  have house_pow_le_pow_house : (r : ℝ) * log_height_single_element b ≤ L * hβ :=
    calc (r : ℝ) * log_height_single_element b ≤ L * log_height_single_element b := mul_le_mul_of_nonneg_right h_r_in_l corollary_Q
      _ ≤ L * hβ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg L)
  linarith

private lemma valuation_sum_bound_height_and_lattice_definitions {k L hβ hγ r : ℕ} (β γ : Fin k → K)
    (quot_bound : ∀ j, log_height_single_element (β j) ≤ hβ) (h_house_bound_7 : ∀ j, log_height_single_element (γ j) ≤ hγ) (hr : r ≤ L)
    (G : Finset (Fin k)) :
    log_height_single_element (∑ j ∈ G, γ j * β j ^ r) ≤ k * ((hγ : ℝ) + L * hβ + 1) := by
  have hsum := (height_axioms_height_and_lattice_definitions_2 K).1 (Fin k) G (fun j => γ j * β j ^ r)
  have h_upper_bound_4 : ∑ j ∈ G, log_height_single_element (γ j * β j ^ r) ≤ G.card * ((hγ : ℝ) + L * hβ) := by
    have h := Finset.sum_le_sum (s := G)
      (fun j _ => valuation_mul_pow_bound (β j) (γ j) (quot_bound j) (h_house_bound_7 j) hr)
    rwa [Finset.sum_const, nsmul_eq_mul] at h
  have hcard : (G.card : ℝ) ≤ k := by
    have h := Finset.card_le_univ G
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have nonvanishing_log_representation : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have log_smooth : (G.card : ℝ) * Real.log 2 ≤ G.card * 1 :=
    mul_le_mul_of_nonneg_left nonvanishing_log_representation (Nat.cast_nonneg _)
  have hnn : (0 : ℝ) ≤ hγ + L * hβ + 1 := by positivity
  have hsplit : (G.card : ℝ) * ((hγ : ℝ) + L * hβ + 1) =
      G.card * ((hγ : ℝ) + L * hβ) + G.card * 1 := by ring
  calc log_height_single_element (∑ j ∈ G, γ j * β j ^ r)
      ≤ G.card * ((hγ : ℝ) + L * hβ + 1) := by linarith
    _ ≤ k * ((hγ : ℝ) + L * hβ + 1) := mul_le_mul_of_nonneg_right hcard hnn

theorem subsequence_decomposition_main : subsequence_decomposition := by
  intro K _ _ k L hβ hγ β γ hinj kernel_nonzero hL h_g_d_c quot_bound h_house_bound_7 r hr
  classical
  set V : Finset K := Finset.univ.image (fun j => β j ^ L)
  set grp : K → K := fun v =>
    ∑ j ∈ Finset.univ.filter (fun j => β j ^ L = v), γ j * β j ^ r with h_fiber_bound
  set W : Finset K := V.filter (fun v => grp v ≠ 0)
  have h_span_membership_2 : ∀ w : W, ∃ j, β j ^ L = (w : K) := fun w => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (Finset.mem_filter.1 w.2).1
    exact ⟨j, hj⟩
  refine ⟨W.card, fun s => (W.equivFin.symm s : K), fun s => grp (W.equivFin.symm s),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  · refine And.intro (fun s => ?_) (fun s t hst m hm house_pow_le_pow_house => ?_)
    · obtain ⟨j, hj⟩ := h_span_membership_2 (W.equivFin.symm s)
      change (W.equivFin.symm s : K) ≠ 0
      rw [← hj]
      exact pow_ne_zero _ (kernel_nonzero j)
    · obtain ⟨j, hj⟩ := h_span_membership_2 (W.equivFin.symm s)
      obtain ⟨i, hi⟩ := h_span_membership_2 (W.equivFin.symm t)
      apply hst
      have bounded_integral_power_and_root : (β j / β i) ^ L = 1 := by
        apply h_g_d_c
        refine ⟨L * m, Nat.mul_pos hL hm, ?_⟩
        rw [pow_mul, div_pow, hj, hi]
        exact house_pow_le_pow_house
      have heq : β j ^ L = β i ^ L := by
        rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (kernel_nonzero i))] at bounded_integral_power_and_root
      apply W.equivFin.symm.injective
      apply Subtype.ext
      rw [← hj, ← hi, heq]
  · intro s
    exact (Finset.mem_filter.1 (W.equivFin.symm s).2).2
  · intro s
    obtain ⟨j, hj⟩ := h_span_membership_2 (W.equivFin.symm s)
    simp only [← hj, log_height_single_element_power_rule]
    exact mul_le_mul_of_nonneg_left (quot_bound j) (Nat.cast_nonneg L)
  · intro s
    have h := valuation_sum_bound_height_and_lattice_definitions β γ quot_bound h_house_bound_7 hr.le
      (Finset.univ.filter (fun j => β j ^ L = (W.equivFin.symm s : K)))
    push_cast
    exact h
  · intro m
    have log_height_bound_2 : ∀ j, γ j * β j ^ (L * m + r) = (γ j * β j ^ r) * (β j ^ L) ^ m := by
      intro j
      rw [pow_add, ← pow_mul]
      ring
    simp_rw [log_height_bound_2]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := V)
      (g := fun j => β j ^ L) (fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j))]
    have last_component_2 : ∀ v ∈ V, ∑ i ∈ Finset.univ.filter (fun i => β i ^ L = v),
        γ i * β i ^ r * (β i ^ L) ^ m = grp v * v ^ m := by
      intro v _
      simp only [h_fiber_bound, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2]
    rw [Finset.sum_congr rfl last_component_2,
      ← Finset.sum_filter_of_ne (p := fun v => grp v ≠ 0) (fun v _ h => left_ne_zero_of_mul h)]
    exact ((Equiv.sum_comp W.equivFin.symm (fun w : W => grp w * (w : K) ^ m)).trans
      (Finset.sum_coe_sort W (fun v => grp v * v ^ m))).symm

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
