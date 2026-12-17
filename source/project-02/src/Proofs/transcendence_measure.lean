import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace main_result_236

open Module IntermediateField

theorem int_linear_inequality_cancel (a b c : ℤ) (h : ∀ l : ℕ, (l : ℤ) * a ≤ l * b + c) : a ≤ b := by
  by_contra hab
  rw [not_le] at hab
  have hl := h (c.toNat + 1)
  have hc : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  push_cast at hl
  nlinarith

section
variable {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]

theorem max_one_pow_eq_pow_max_one_transcendence_measure_bounds {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a : Γ) (m : ℕ) :
    max 1 (a ^ m) = (max 1 a) ^ m := by
  rcases le_total 1 a with h | h
  · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
  · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ zero_le h)]

theorem mono (h_log_height_5 : transcendental_valuation_structure) (h_prob : transcendental_extension_field_extension_valuation k K) {ψ : K} (hψ : Transcendental k ψ)
    {m M : ℕ} (h : m ≤ M) : integral_submodule_height_bound_conjectures_3 k ψ m ≤ integral_submodule_height_bound_conjectures_3 k ψ M := by
  have hs := (h_log_height_5 k K h_prob ψ hψ).2.2.2.1
  intro f hf
  rw [hs] at hf ⊢
  intro W hW
  exact (hf W hW).trans (pow_le_pow_right₀ (le_max_left _ _) h)

theorem comp (h_log_height_5 : transcendental_valuation_structure) (h_prob : transcendental_extension_field_extension_valuation k K) {ψ φ : K} (hψ : Transcendental k ψ)
    (hφ : Transcendental k φ) {m : ℕ} (hm : φ ∈ integral_submodule_height_bound_conjectures_3 k ψ m) (l : ℕ) :
    integral_submodule_height_bound_conjectures_3 k φ l ≤ integral_submodule_height_bound_conjectures_3 k ψ (m * l) := by
  have hs := (h_log_height_5 k K h_prob ψ hψ).2.2.2.1
  have ht := (h_log_height_5 k K h_prob φ hφ).2.2.2.1
  rw [hs] at hm
  intro f hf
  rw [ht] at hf
  rw [hs]
  intro W hW
  refine (hf W hW).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ zero_le (max_le (one_le_pow₀ (le_max_left _ _)) (hm W hW)) l

theorem transcendence_measure_power (h_log_height_5 : transcendental_valuation_structure) (h_prob : transcendental_extension_field_extension_valuation k K) {ψ : K} (hψ : Transcendental k ψ)
    {m : ℕ} (hm : 0 < m) (l : ℕ) : integral_submodule_height_bound_conjectures_3 k (ψ ^ m) l = integral_submodule_height_bound_conjectures_3 k ψ (m * l) := by
  have hs := (h_log_height_5 k K h_prob ψ hψ).2.2.2.1
  have ht := (h_log_height_5 k K h_prob (ψ ^ m) (hψ.pow hm)).2.2.2.1
  ext f
  rw [hs, ht]
  refine forall_congr' fun W => imp_congr_right fun _ => ?_
  rw [map_pow, max_one_pow_eq_pow_max_one_transcendence_measure_bounds, pow_mul]

theorem fin (e : core_hypotheses_bundle) (hsep : conjecture_main_properties) (h_log_height_5 : transcendental_valuation_structure) (h_prob : transcendental_extension_field_extension_valuation k K) {ψ : K}
    (hψ : Transcendental k ψ) (m : ℕ) : FiniteDimensional k (integral_submodule_height_bound_conjectures_3 k ψ m) := by
  have : FiniteDimensional k⟮ψ⟯ K := (hsep k K h_prob).1 ψ hψ
  obtain ⟨c, hc⟩ := e.slope k K ψ hψ this
  have hd : 0 < finrank k⟮ψ⟯ K := Module.finrank_pos
  set M := c.toNat + m + 1 with hM
  have h1 := hc M
  rw [abs_le] at h1
  have hc' : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  have hpos : 0 < finrank k (integral_submodule_height_bound_conjectures_3 k ψ M) := by
    have hd' : (1 : ℤ) ≤ finrank k⟮ψ⟯ K := by exact_mod_cast hd
    have : (0 : ℤ) < finrank k (integral_submodule_height_bound_conjectures_3 k ψ M) := by
      push_cast [hM] at h1
      nlinarith
    exact_mod_cast this
  have := Module.finite_of_finrank_pos hpos
  exact Submodule.finiteDimensional_of_le (mono h_log_height_5 h_prob hψ (by omega : m ≤ M))

end

theorem h_vanishes_on_U : prop_l_power_degree_formula_implication := by
  intro e hsep h_log_height_5 k K _ _ _ _ h_prob ψ m hψ
  have h_const : FiniteDimensional k⟮ψ⟯ K := (hsep k K h_prob).1 ψ hψ
  obtain ⟨c, hc⟩ := e.slope k K ψ hψ h_const
  refine ⟨fin e hsep h_log_height_5 h_prob hψ m, fun hm => ?_, fun φ h_max_ideal_prop hφ => ?_⟩
  · have h_property_7 := hψ.pow hm
    have : FiniteDimensional k⟮ψ ^ m⟯ K := (hsep k K h_prob).1 _ h_property_7
    obtain ⟨c', hc'⟩ := e.slope k K _ h_property_7 this
    have key : ∀ l : ℕ, |((finrank k⟮ψ ^ m⟯ K : ℤ) - m * finrank k⟮ψ⟯ K) * l| ≤ c + c' := by
      intro l
      have h1 := hc (m * l)
      have h2 := hc' l
      rw [transcendence_measure_power h_log_height_5 h_prob hψ hm l] at h2
      rw [abs_le] at h1 h2 ⊢
      push_cast at h1 h2
      constructor <;> nlinarith
    have a1 := int_linear_inequality_cancel (finrank k⟮ψ ^ m⟯ K) (m * finrank k⟮ψ⟯ K) (c + c')
      (fun l => by have := abs_le.mp (key l); nlinarith)
    have a2 := int_linear_inequality_cancel (m * finrank k⟮ψ⟯ K) (finrank k⟮ψ ^ m⟯ K) (c + c')
      (fun l => by have := abs_le.mp (key l); nlinarith)
    exact_mod_cast le_antisymm a1 a2
  · have : FiniteDimensional k⟮φ⟯ K := (hsep k K h_prob).1 φ hφ
    obtain ⟨c', hc'⟩ := e.slope k K φ hφ this
    have a := int_linear_inequality_cancel (finrank k⟮φ⟯ K) (m * finrank k⟮ψ⟯ K) (c + c') (by
      intro l
      have := fin e hsep h_log_height_5 h_prob hψ (m * l)
      have h0 : finrank k (integral_submodule_height_bound_conjectures_3 k φ l) ≤ finrank k (integral_submodule_height_bound_conjectures_3 k ψ (m * l)) :=
        Submodule.finrank_mono (comp h_log_height_5 h_prob hψ hφ h_max_ideal_prop l)
      have k_nonneg : (finrank k (integral_submodule_height_bound_conjectures_3 k φ l) : ℤ) ≤ finrank k (integral_submodule_height_bound_conjectures_3 k ψ (m * l)) := by
        exact_mod_cast h0
      have h1 := hc (m * l)
      have h2 := hc' l
      rw [abs_le] at h1 h2
      push_cast at h1 h2
      nlinarith)
    exact_mod_cast a

end main_result_236

theorem main_result_236 : prop_l_power_degree_formula_implication := main_result_236.h_vanishes_on_U

end bounded_height_framework.smooth_proper_integral_curve
