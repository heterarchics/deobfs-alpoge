import Proofs.valuation_finitary_sum_properties
import Proofs.integral_point_characterization
import Proofs.frame_derivative_root
import Proofs.valuation_residue_approximation

namespace bounded_height_framework.reduced_basis_valuation.counting_bound_axioms

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem valuation_sum_identity_nonzero_conditional : nonzero_valuation_sum_identity_conditional := by
  intro hC hP hG hA hK h_module_ext morphism_evaluation_at_points L Ω F _ _ _ _ _ _ b S V hb hV f β a hf hβ a0
  have k := hK L Ω F b S V hb hV
  have ch := h_module_ext L Ω F b S V hb hV f hf
  let φ : F → ℤ := fun u => ∑ᶠ (x) (_ : V.height_function_structure_valuation_module_main_theorems b f β x), x.to_fin_conversion u - ∑ᶠ (β') (_ : V.affine_line_cover_data Ω f β β'), V.lift_to_pair_construction Ω β' u
  have mul : ∀ u u', u ≠ 0 → u' ≠ 0 → φ (u * u') = φ u + φ u' := fun u u' h h' => by
    simp only [φ, haar_measure_mul hC _ h h', k.matrix_mul_2x2_entry _ u u' h h']
    rw [tsum_add_finitely_supported (V.affine_line_cover_data Ω f β) ((ch.fin β).subset fun _ h => h.1) ((ch.fin β).subset fun _ h => h.1)]
    ring
  have int : ∀ u ∈ V.A Ω f, (∀ i, V.v i u = 1) → φ u = 0 := fun u hu h => by
    simp only [φ, morphism_evaluation_at_points L Ω F b S V hb hV f β hf hβ u hu h, fun γ => k.eq_adjoined_ideal_of_homogeneous_agreement γ u 1 (by simp [h]), one_smul, sub_self]
  have ne : ∀ u, (∀ i, V.v i u = 1) → u ≠ 0 := fun u h h0 => by simpa [h0] using h β.1
  have unit : ∀ u, (∀ i, V.v i u = 1) → φ u = 0 := fun u h => by
    obtain ⟨p, p1, p2, -⟩ := ch.clear u
    have h1 : ∀ i, V.v i (aeval f p) = 1 := fun i => ((hG L Ω F b hb _ f (ch.val_ev_dominated_by_const i)).1 p).trans p1
    have h2 : ∀ i, V.v i (aeval f p * u) = 1 := fun i => by rw [map_mul, h1, h, one_mul]
    have h3 := mul _ _ (ne _ h1) (ne _ h)
    rw [int _ ⟨p2, fun i => (h2 i).le⟩ h2, int _ ⟨fun x hx => ?_, fun i => (h1 i).le⟩ h1] at h3
    · omega
    · rw [aeval_eq_sum_range]
      exact x.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation _ _ _ fun n _ => by
        simpa [Algebra.smul_def] using x.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (x.zero_algebraMap hC.trivial_on_base _) (x.place_vanishes_at_power hC hx n)
  have power_2 : ∀ u, u ≠ 0 → ∀ n : ℕ, φ (u ^ n) = n * φ u := fun u h n => by
    induction n with
    | zero => simpa using unit 1 (by simp)
    | succ n ih => rw [pow_succ, mul _ _ (pow_ne_zero _ h) h, ih]; push_cast; ring
  have := hb.closed
  have monomial_weight : ∀ m : ℕ, ((m + 1 : ℕ) : ℤ) ∣ φ a := fun m => by
    have : ∀ i, ∃ c : Ω, V.v i a = b c ^ (m + 1) := fun i => by
      obtain ⟨c, hc⟩ := (k.h_derivation_prop i).2 a
      obtain ⟨e, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c m.succ_pos
      exact ⟨e, by rw [hc, map_pow]⟩
    choose c hc using this
    have pos : ∀ i, 0 < b (c i) := fun i => pos_iff_ne_zero.2 fun h => a0 (by simpa [h] using hc i)
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => b (c i)) ⟨β.1, Finset.mem_univ _⟩
    obtain ⟨u, hu⟩ := hA L Ω F b hb S.ι V.v hV.inj k.h_derivation_prop (fun i => algebraMap Ω F (c i)) _ (pos j)
    have h1 : ∀ i, V.v i u = b (c i) := fun i =>
      (Valuation.map_eq_of_sub_lt _ (by
        rw [hV.ext]; exact (hu i).trans_le (hj i (Finset.mem_univ i)))).trans (hV.ext _ _)
    have u0 : u ≠ 0 := fun h => (pos j).ne (by simpa [h] using h1 j)
    have h2 := mul (a / u ^ (m + 1)) _ (div_ne_zero a0 (pow_ne_zero _ u0)) (pow_ne_zero (m + 1) u0)
    rw [div_mul_cancel₀ _ (pow_ne_zero _ u0), unit (a / _) fun i => by
      rw [map_div₀, map_pow, h1, hc, div_self (pow_ne_zero _ (pos i).ne')], power_2 u u0, zero_add] at h2
    exact ⟨_, h2⟩
  exact sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (monomial_weight (φ a).natAbs) (Nat.lt_succ_self _))

end bounded_height_framework.reduced_basis_valuation.counting_bound_axioms
