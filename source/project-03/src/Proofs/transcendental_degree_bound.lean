import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace main_transcendental_sum_result

open Module IntermediateField

theorem bound (hE : homogeneous_vanishing_height) {M : auxiliary_polynomial_system_height_bound_transcendence} (Γ : matrix_filtration_data M) (ψ : M.K) (Z : divisor_chart_data Γ ψ)
    (hψ : Transcendental M.F ψ) (m : ℕ) (f : Γ.V) (hf : f.1 ∈ integral_pair_set M.F ψ m) :
    Γ.ρ f ∈ valuation_power_stabilizer M.residue_field_field_extension_valuation (fun Q => Γ.ρ (Z.t Q)) m := by
  refine Submodule.subset_span ?_
  intro Q hQ
  obtain ⟨hg, heq⟩ := Z.germ Q hQ
  have h1 := ((hE M Γ Q (Z.A Q) ψ hg hψ).2 _ heq).2.1 m f.1 f.2 hf
  have h2 : Γ.ρ (Z.t Q ^ m * f) ∈ (Q : Set Γ.L) := by
    rw [← hg.image]
    exact ⟨_, by simpa using h1, rfl⟩
  simpa [map_mul, map_pow] using h2

theorem le (hD : entropy_structure) {M : auxiliary_polynomial_system_height_bound_transcendence} (Γ : matrix_filtration_data M) (ψ : M.K) (Z : divisor_chart_data Γ ψ)
    (hψ : Transcendental M.F ψ) :
    ∑ Q ∈ Z.S, valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation Q (Γ.ρ (Z.t Q)) ≤ finrank M.F⟮ψ⟯ M.K := by
  have over_field : ∀ Q ∈ Z.S, Over M.residue_field_field_extension_valuation Q := Z.divisor.1
  have h := hD M Z.S (fun _ => Γ) (fun Q => Q.1) (fun Q => Z.A Q.1) ψ
    (fun Q => (Z.germ Q.1 (over_field Q.1 Q.2)).1) ?_ hψ (fun Q => Z.t Q.1)
    (fun Q => (Z.germ Q.1 (over_field Q.1 Q.2)).2)
  · rwa [Finset.sum_coe_sort Z.S (fun Q => valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation Q (Γ.ρ (Z.t Q)))] at h
  · intro Q Q' h
    apply Subtype.ext
    have hQ := (Z.germ Q.1 (over_field Q.1 Q.2)).1.image
    have hQ' := (Z.germ Q'.1 (over_field Q'.1 Q'.2)).1.image
    have h' : Z.A Q.1 = Z.A Q'.1 := h
    rw [h'] at hQ
    exact SetLike.coe_injective (hQ.symm.trans hQ')

theorem upper_tail_sup (h_field_ext : field_extension_properties_structure) (h_last_5 : conjecture_main_properties) (hG : hydra_step_closure_properties) (hP : power_degree_formula)
    (symplectic_faithful : good_hypothesis) (hE : homogeneous_vanishing_height) (h_gen_result : quotient_trdeg_lemmas) {M : auxiliary_polynomial_system_height_bound_transcendence} (Γ : matrix_filtration_data M) (ψ : M.K)
    (Z : divisor_chart_data Γ ψ) (hψ : Transcendental M.F ψ) :
    finrank M.F⟮ψ⟯ M.K ≤ ∑ Q ∈ Z.S, valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation Q (Γ.ρ (Z.t Q)) := by
  have house_one_le_one_house_function_and_theta_polynomials : transcendental_extension_field_extension_valuation M.F M.K := M.function.1
  have hfin : FiniteDimensional M.F⟮ψ⟯ M.K := (h_last_5 M.F M.K house_one_le_one_house_function_and_theta_polynomials).1 ψ hψ
  obtain ⟨c, hc⟩ := h_field_ext.slope M.F M.K ψ hψ hfin
  obtain ⟨c', hc'⟩ := hG M.residue_field_field_extension_valuation Γ.L (symplectic_faithful M Γ).2.1
  have key : ∀ m : ℕ, (m * finrank M.F⟮ψ⟯ M.K : ℤ) - c ≤
      c' + m * ∑ Q ∈ Z.S, valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation Q (Γ.ρ (Z.t Q)) := by
    intro m
    have hfd : FiniteDimensional M.F (integral_pair_set M.F ψ m) := (hP M.F M.K house_one_le_one_house_function_and_theta_polynomials ψ m hψ).1
    obtain ⟨E', h_exists_field, extension_data⟩ := h_gen_result M Γ (integral_pair_set M.F ψ m) hfd
    obtain ⟨h_exists_8, hsle⟩ := hc' (fun Q => Γ.ρ (Z.t Q)) Z.S m Z.divisor
    have hle : E' ≤ valuation_power_stabilizer M.residue_field_field_extension_valuation (fun Q => Γ.ρ (Z.t Q)) m := by
      intro y hy
      have hy' : y ∈ (E' : Set Γ.L) := hy
      rw [h_exists_field] at hy'
      obtain ⟨f, hf, rfl⟩ := hy'
      exact bound hE Γ ψ Z hψ m f hf
    have h1 := Submodule.finrank_mono hle
    have h3 : (finrank M.F (integral_pair_set M.F ψ m) : ℤ) ≤
        c' + m * ∑ Q ∈ Z.S, valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation Q (Γ.ρ (Z.t Q)) := by
      exact_mod_cast extension_data ▸ h1.trans hsle
    have h2 := (abs_le.mp (hc m)).1
    linarith
  by_contra hlt
  rw [not_le] at hlt
  set d := ∑ Q ∈ Z.S, valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation Q (Γ.ρ (Z.t Q))
  set n := finrank M.F⟮ψ⟯ M.K
  have hm := key (c.toNat + c' + 1)
  have hc0 : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  have hmul : ((c.toNat + c' + 1 : ℕ) : ℤ) * (d + 1) ≤ (c.toNat + c' + 1 : ℕ) * n := by
    exact_mod_cast Nat.mul_le_mul_left _ hlt
  push_cast at hm hmul
  nlinarith

end main_transcendental_sum_result

theorem main_transcendental_sum_result : prop_m_field_extension_valuation := by
  intro h_field_ext h_last_5 hG hP symplectic_faithful hE hD h_gen_result M Γ ψ Z hψ
  exact ⟨le_antisymm (main_transcendental_sum_result.le hD Γ ψ Z hψ)
      (main_transcendental_sum_result.upper_tail_sup h_field_ext h_last_5 hG hP symplectic_faithful hE h_gen_result Γ ψ Z hψ),
    fun m f hf => main_transcendental_sum_result.bound hE Γ ψ Z hψ m f hf⟩

end bounded_height_framework.smooth_proper_integral_curve
