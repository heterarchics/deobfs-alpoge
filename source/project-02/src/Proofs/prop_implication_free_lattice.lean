import Proofs.sigma_embedding_bounds
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

theorem main_result_b : main_number_theoretic_result := by
  intro k hT hO hA hF hC hP L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE φ ε hφ hc hε
  have extended_model := k.local_existence_main hb
  obtain ⟨a, ha0, ha⟩ := extended_model.both _ _ hφ.2 (hP L Ω F t hb hg ρ r E η ξ hE).2
  have hi : finite_dg_structure fun b : ring_hom_data L t => if neg_log (b.1 a) = 0 then (0 : ℝ) else 1 :=
    extended_model.map₂ (fun u _ => if u = 0 then (0 : ℝ) else 1) _ _ (by simp) (extended_model.product a ha0).1 hφ
  set χ : ring_hom_data L t → ℝ := fun b => if neg_log (b.1 a) = 0 then (0 : ℝ) else 1 with hχ
  have hm : 0 ≤ step_mean χ := extended_model.integral_axioms_2.nonneg χ hi fun b => by
    simp only [hχ, Pi.zero_apply]
    split_ifs <;> norm_num
  have he : 0 < ε / (step_mean χ + 1) := by positivity
  have hs : finite_dg_structure ((ε / (step_mean χ + 1)) • χ) := extended_model.map₂ (fun u _ => (ε / (step_mean χ + 1)) * u) _ _ (by simp) hi hi
  have hy : finite_dg_structure (φ + (ε / (step_mean χ + 1)) • χ) := extended_model.map₂ (fun u v => u + v) _ _ (by simp) hφ hs
  set y := φ + (ε / (step_mean χ + 1)) • χ with h_directed
  have good : ∀ b : ring_hom_data L t, b.1 a = 1 → ∀ n ≥ 3, ∃ d, good_function_structure_probabilistic_independence_bounds L t E n b.1 d (y b) := fun b h n hn => by
    obtain ⟨h0, S, M, hM, hS, hc⟩ := ha b h
    obtain ⟨G, hG⟩ := (hT L Ω F t hb hg E.X b S M hM.model ∅ hM).2.2 hS n hn
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M ∅ n G _ hM hG (by simpa [h_directed, hχ, h0, h, valuation_one_eq_zero_reduced_basis_valuation] using hc)
  have all : ∀ b : ring_hom_data L t, ∃ n₀, ∀ n ≥ n₀, ∃ d, good_function_structure_probabilistic_independence_bounds L t E n b.1 d (y b) := fun b => by
    by_cases h : b.1 a = 1
    · exact ⟨3, good b h⟩
    obtain ⟨S, M, P, hM, hc⟩ := hc b _ he
    obtain ⟨n₀, hn₀⟩ := (hT L Ω F t hb hg E.X b S M hM.model P hM).2.1
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨G, hG⟩ := hn₀ n hn
    have h' : neg_log (b.1 a) ≠ 0 := fun e => h <| by
      have h0 : b.1 a ≠ 0 := by simpa using ha0
      exact le_antisymm ((valuation_antitone_reduced_basis_valuation_3 one_ne_zero h0).1 (by rw [valuation_one_eq_zero_reduced_basis_valuation, e]))
        ((valuation_antitone_reduced_basis_valuation_3 h0 one_ne_zero).1 (by rw [valuation_one_eq_zero_reduced_basis_valuation, e]))
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M P n G _ hM hG (by simpa [h_directed, hχ, h', threshold_power] using hc)
  choose n₀ hn₀ using all
  obtain ⟨N₀, hN₀⟩ := hy.1
  obtain ⟨N, j, hN, hj⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  obtain ⟨s, hs'⟩ := extended_model.finite N (fun b => b.1 a = 1) ⟨a, ha0, fun _ h => h⟩
  refine ⟨y, max 3 (s.sup n₀), hy, ?_, fun b => ?_⟩
  · rw [h_directed, extended_model.integral_axioms_2.add _ _ hφ hs, extended_model.integral_axioms_2.smul _ _ hi, add_le_add_iff_left, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  rcases hs' b with h | ⟨b', hb', h⟩
  · exact good b h _ (le_max_left _ _)
  obtain ⟨γ, hm⟩ := extended_model.conj N b b' h
  obtain ⟨d, h1, z, μ, 𝒱, h2, h3⟩ := hn₀ b' _ ((Finset.le_sup hb').trans (le_max_right 3 _))
  have hm' : b.row_op_closed_property (j γ).τ b' := fun a => by rw [hj.base, hm a]
  obtain ⟨p1, p2⟩ := hF L Ω F t hb hg ρ r E η ξ hE _ (hj.fixed γ) b b' _ d hm'
  obtain ⟨μ', sub_index_family, two_pow_le_ack_three, -⟩ := hC L Ω F t hb hg ρ r E η ξ hE _ (hj.fixed γ) b b' _ d μ 𝒱 z hm' h3
  have e : y b = y b' := hN₀ b b' fun a ha' => h a (hN ha')
  exact ⟨_, p1 h1, z, μ', sub_index_family, e ▸ p2 z _ h2, two_pow_le_ack_three⟩

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
