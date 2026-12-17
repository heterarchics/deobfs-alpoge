import Proofs.curve_genus_conjecture
import Proofs.volume_divisor_height

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.filter_structure_shift_lift_convexity

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain smooth_proper_integral_curve IsLocalRing

theorem le (s : global_height_conjecture) {F : Type} [Field F] [NumberField F] {C : smooth_proper_integral_curve F} {h : ℝ} (H : height_sum_bound_scheme_height_bounds C h) :
    height_bound_for_number_field C h := fun E _ _ _ C' p S n hp hS =>
  H E C' p S n hp fun l hl => s E C' _ _ (diophantine_approximation_main_3.main_result_height_difference_bound.valuation_subring_proper _) (hS l hl)

theorem quadratic_integral_bound (s : global_height_conjecture) (h : genus_bound_with_ratios) : conjecture_genus_bound :=
  fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => le s (h F C S N c d e f)

theorem scaled_genus_bound_result (s : global_height_conjecture) (h : genus_bound_scaled_by_N) : parametric_height_bound :=
  fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => le s (h F C S N c d e f)

theorem perturbed_point (s : global_height_conjecture) (h : genus_bound_discriminant_plus_prime_sum) : conjecture_genus_log_discriminant :=
  fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => le s (h F C S N c d e f)

theorem valuation_scaling_existence_valuation_ring_core {F : Type} [Field F] {C : smooth_proper_integral_curve F} {O : ValuationSubring F} {m : ℕ} (hm : 0 < m)
    (h : smoothness_condition_at_level_m C O m) : ∃ ν : ℕ, scheme_height_bound_property C O (ν / m) ∧ height_one_bound_property C O (ν * m) := by
  classical
  obtain ⟨ν, 𝒳, _, t, i, U, ω, c, hM, hA, h⟩ := h
  let p (n : ℕ) : Prop := ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
    (∀ p ∈ T, p ≫ t = o ∧ ¬(t.stalkMap (p (closedPoint k))).hom.FormallySmooth) ∧ T.card = n
  have coefficient_true_branch (y z) (hz : z ∈ U y) : flat_submodular_inequality t (U y) (c y • ω) z (if (t.stalkMap z).hom.FormallySmooth then 1 else m) := by
    split_ifs with h'
    exacts [.inl rfl, ((h y).2.2 z hz).2 h']
  obtain ⟨k, _, o, T, hT, e⟩ : p (Nat.findGreatest p ν) :=
    Nat.findGreatest_spec ν.zero_le ⟨F, _, spec O.subtype, ∅, by simp, rfl⟩
  refine ⟨Nat.findGreatest p ν, ⟨ν, 𝒳, _, t, i, _, hM, fun z => by split_ifs <;> omega,
    fun y => ⟨_, _, (h y).1, (h y).2.1, coefficient_true_branch y⟩, fun k _ o T hT => ?_⟩, ν, 𝒳, _, t, i, _, U, ω, c, hM,
    fun y => ⟨(h y).1, (h y).2.1, coefficient_true_branch y y (h y).1, fun z hz => ((h y).2.2 z hz).1⟩, hA, k, _, o, T, hT, ?_⟩
  · have h1 : (T : Set (Spec (.of k) ⟶ 𝒳)).encard ≤ ν := (Set.encard_le_encard fun p hp => hT p hp).trans (hM.2.2.2.2 k o)
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at h1
    rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul, mul_one_div]
    gcongr
    exact Nat.le_findGreatest h1 ⟨k, _, o, T, hT, rfl⟩
  · rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, smul_eq_mul, e]

theorem finite_2 (s : global_height_conjecture) (h : curve_existence_rational_height_condition) : existence_of_curves_with_smoothness := fun F _ _ g m hg hm =>
  (h F g m hg hm).imp fun _ h => h.imp fun _ h C hC H => h C hC fun l hl =>
    (valuation_scaling_existence_valuation_ring_core (Nat.pos_of_ne_zero fun e => by simp [e] at hm) (H l hl)).imp fun _ h =>
      ⟨h.1, s F C _ _ (diophantine_approximation_main_3.main_result_height_difference_bound.valuation_subring_proper _) h.2⟩

end bounded_height_framework.scheme_height_bounds.filter_structure_shift_lift_convexity
