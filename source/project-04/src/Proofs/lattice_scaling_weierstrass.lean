module
public import Proofs.theta_series_j_invariant
public import Proofs.elliptic_lattice_scaling
public import Proofs.lattice_torsion_points
public import Proofs.lattice_quotient_projection
public import Proofs.torsion_pairing_matrix
public import Proofs.matrix_factorization_finite
public import Proofs.weierstrass_p_differential

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open WeierstrassCurve.Affine
open scoped MatrixGroups Classical

private noncomputable def lattice_equiv_of_scaling_j_invariant_torsion (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) : L.lattice ≃ L'.lattice where
  toFun l := ⟨c * l, (h _).2 (by rw [inv_mul_cancel_left₀ hc]; exact l.2)⟩
  invFun l := ⟨c⁻¹ * l, (h _).1 l.2⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ hc _)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ hc _)

private lemma generator_scaling {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) (n : ℕ) : L'.G n = (c ^ n)⁻¹ * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (lattice_equiv_of_scaling_j_invariant_torsion L L' hc h).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((c * l : ℂ) ^ n)⁻¹ = (c ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹
  rw [mul_pow, mul_inv]

private lemma weierstrass_p_scaling_j_invariant_torsion {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) (z : ℂ) :
    L'.weierstrassP (c * z) = (c ^ 2)⁻¹ * L.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (lattice_equiv_of_scaling_j_invariant_torsion L L' hc h).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (c * z - c * l) ^ 2 - 1 / (c * l) ^ 2 = (c ^ 2)⁻¹ * (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv, mul_sub]

private lemma hasse_expansion_formula {V : WeierstrassCurve ℂ} {Λ : PeriodPair} {c : ℂ}
    {σ : ℍ} (p : ℕ) (hΛ : period_pair_matches_invariants V Λ) (hc : c ≠ 0)
    (h_reduce_poly_id : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (period_pair_from_tau σ).lattice, z = c * ω) (u : Fin 2 → ZMod p) :
    scaled_weierstrass_triple 0 p u σ = V.c₄ * V.c₆ / V.Δ * (weierstrass_x_coord_valuation_height_bounds_5_2 V Λ (c * combined_index_map p u σ) + V.b₂ / 12) := by
  have h : ∀ z, z ∈ Λ.lattice ↔ c⁻¹ * z ∈ (period_pair_from_tau σ).lattice := fun z => by
    rw [h_reduce_poly_id]
    refine ⟨?_, fun hz => ⟨_, hz, (mul_inv_cancel_left₀ hc z).symm⟩⟩
    rintro ⟨ω, hω, rfl⟩
    rwa [inv_mul_cancel_left₀ hc]
  have hg₂ : Λ.g₂ = (c ^ 4)⁻¹ * (period_pair_from_tau σ).g₂ := by
    rw [PeriodPair.g₂, PeriodPair.g₂, generator_scaling hc h]
    ring
  have hg₃ : Λ.g₃ = (c ^ 6)⁻¹ * (period_pair_from_tau σ).g₃ := by
    rw [PeriodPair.g₃, PeriodPair.g₃, generator_scaling hc h]
    ring
  have h₄ : V.c₄ = (c ^ 4)⁻¹ * eisenstein_g2_scaled σ := by
    have h₁ := hΛ.1
    rw [hg₂] at h₁
    rw [eisenstein_g2_scaled]
    linear_combination (-12 : ℂ) * h₁
  have h₆ : V.c₆ = (c ^ 6)⁻¹ * eisenstein_g3_scaled σ := by
    have h₁ := hΛ.2
    rw [hg₃] at h₁
    rw [eisenstein_g3_scaled]
    linear_combination (-216 : ℂ) * h₁
  have hΔ : V.Δ = (c ^ 12)⁻¹ * discriminant_j_invariant σ := by
    have hr := V.c_relation
    rw [h₄, h₆] at hr
    rw [discriminant_j_invariant]
    linear_combination (1 / 1728 : ℂ) * hr
  have hx : weierstrass_x_coord_valuation_height_bounds_5_2 V Λ (c * combined_index_map p u σ) + V.b₂ / 12 = (c ^ 2)⁻¹ * weierstrass_p_at_lattice_point p u σ := by
    rw [weierstrass_x_coord_valuation_height_bounds_5_2, sub_add_cancel, weierstrass_p_scaling_j_invariant_torsion hc h, weierstrass_p_at_lattice_point]
  have hk : (c ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hc)
  rw [h₄, h₆, hΔ, hx]
  rw [show (c ^ 4)⁻¹ * eisenstein_g2_scaled σ * ((c ^ 6)⁻¹ * eisenstein_g3_scaled σ) / ((c ^ 12)⁻¹ * discriminant_j_invariant σ) *
      ((c ^ 2)⁻¹ * weierstrass_p_at_lattice_point p u σ) =
      (c ^ 12)⁻¹ * (eisenstein_g2_scaled σ * eisenstein_g3_scaled σ * weierstrass_p_at_lattice_point p u σ) / ((c ^ 12)⁻¹ * discriminant_j_invariant σ) by ring,
    mul_div_mul_left _ _ hk]
  rfl

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem tau_twist_weierstrass_coord (f : Frame W p L) (hj : j_invariant_variant W ≠ 0) (hj' : j_invariant_variant W ≠ 1728)
    (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a : F →+* L) (τ : ℂ ≃+* ℂ) (hτ : ∀ x, τ (f.ι x) = f.ι (s x))
    {Λ₁ Λ₂ : PeriodPair} {c₁ c₂ : ℂ} (h_lambda1 : period_pair_matches_invariants (W.map (f.ι.comp a)) Λ₁) (hc₁ : c₁ ≠ 0)
    (lattice_char_2 : ∀ z, z ∈ Λ₁.lattice ↔ ∃ ω ∈ (period_pair_from_tau (f.τ a)).lattice, z = c₁ * ω)
    (def_x : period_pair_matches_invariants (W.map (f.ι.comp ((s : L →+* L).comp a))) Λ₂) (hc₂ : c₂ ≠ 0)
    (lattice_char : ∀ z, z ∈ Λ₂.lattice ↔ ∃ ω ∈ (period_pair_from_tau (f.τ ((s : L →+* L).comp a))).lattice, z = c₂ * ω)
    (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp ((s : L →+* L).comp a))) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
      point_map_of_curve_eq (τ : ℂ →+* ℂ) h (shift_vector (W.map (f.ι.comp a)) Λ₁ (c₁ * combined_index_map p v (f.τ a))) =
        shift_vector (W.map (f.ι.comp ((s : L →+* L).comp a))) Λ₂
          (c₂ * combined_index_map p ((ε • f.S s a) *ᵥ v) (f.τ ((s : L →+* L).comp a))) := by
  set b := (s : L →+* L).comp a
  set h_cubic_bound_8 := W.map (f.ι.comp a)
  set weight_bracket_coefficients := W.map (f.ι.comp b) with h_bound_74
  have hF := weierstrass_p_main_result
  obtain ⟨e₁, he₁, torsion_point_exists⟩ := torsion_points_via_scaled_lattice (f.τ a) p h_lambda1 hc₁ lattice_char_2
  obtain ⟨e₂, he₂, h_torsion_scaled_lattice⟩ := torsion_points_via_scaled_lattice (f.τ b) p def_x hc₂ lattice_char
  have hΔ : W.Δ ≠ 0 := fun h₀ => hj (by simp [j_invariant_variant, h₀])
  have h₄ : W.c₄ ≠ 0 := fun h₀ => hj (by simp [j_invariant_variant, h₀])
  have h₆ : W.c₆ ≠ 0 := fun h₀ => hj' (by
    rw [j_invariant_variant, div_eq_iff hΔ]
    linear_combination (-1 : F) * W.c_relation + W.c₆ * h₀)
  have hK : weight_bracket_coefficients.c₄ * weight_bracket_coefficients.c₆ / weight_bracket_coefficients.Δ ≠ 0 := by
    rw [h_bound_74, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
    exact div_ne_zero (mul_ne_zero ((map_ne_zero _).2 h₄) ((map_ne_zero _).2 h₆))
      ((map_ne_zero _).2 hΔ)
  have det_bound_divisibility : (f.S s a).det ≠ 0 := by
    intro h₀
    have h₁ := f.det s a
    rw [h₀, ZMod.val_zero, pow_zero] at h₁
    exact f.root.ne_one (Fact.out : p.Prime).one_lt (s.injective (h₁.trans (map_one s).symm))
  have hX : ∀ v, (τ : ℂ →+* ℂ) (weierstrass_x_coord_valuation_height_bounds_5_2 h_cubic_bound_8 Λ₁ (c₁ * combined_index_map p v (f.τ a))) =
      weierstrass_x_coord_valuation_height_bounds_5_2 weight_bracket_coefficients Λ₂ (c₂ * combined_index_map p (f.S s a *ᵥ v) (f.τ b)) := by
    intro v
    have key : τ (scaled_weierstrass_triple 0 p v (f.τ a)) = scaled_weierstrass_triple 0 p (f.S s a *ᵥ v) (f.τ b) := by
      rw [← f.eq_scaled_weierstrass, hτ, f.galois_action_on_frame_coordinates, f.eq_scaled_weierstrass]
    rw [hasse_expansion_formula p h_lambda1 hc₁ lattice_char_2 v,
      hasse_expansion_formula p def_x hc₂ lattice_char (f.S s a *ᵥ v)] at key
    have hc₄ : τ h_cubic_bound_8.c₄ = weight_bracket_coefficients.c₄ := by rw [← h]; exact (WeierstrassCurve.map_c₄ h_cubic_bound_8 (τ : ℂ →+* ℂ)).symm
    have c6_ne_zero_2 : τ h_cubic_bound_8.c₆ = weight_bracket_coefficients.c₆ := by rw [← h]; exact (WeierstrassCurve.map_c₆ h_cubic_bound_8 (τ : ℂ →+* ℂ)).symm
    have hd : τ h_cubic_bound_8.Δ = weight_bracket_coefficients.Δ := by rw [← h]; exact (WeierstrassCurve.map_Δ h_cubic_bound_8 (τ : ℂ →+* ℂ)).symm
    have hb₂ : τ h_cubic_bound_8.b₂ = weight_bracket_coefficients.b₂ := by rw [← h]; exact (WeierstrassCurve.map_b₂ h_cubic_bound_8 (τ : ℂ →+* ℂ)).symm
    simp only [map_mul, map_div₀, map_add, map_ofNat, hc₄, c6_ne_zero_2, hd, hb₂] at key
    exact add_right_cancel (mul_left_cancel₀ hK key)
  have pm_intertwining_2 : ∀ v, torsion_embedding_matrix e₁ e₂ (point_map_of_curve_eq (τ : ℂ →+* ℂ) h) *ᵥ v = f.S s a *ᵥ v ∨
      torsion_embedding_matrix e₁ e₂ (point_map_of_curve_eq (τ : ℂ →+* ℂ) h) *ᵥ v = -(f.S s a *ᵥ v) := by
    intro v
    by_cases fatou_component : v = 0
    · left
      simp [fatou_component]
    refine Or.imp (fun e => he₂.1 e) (fun e => he₂.1 e) ?_
    rw [isomorphism_matrix_commutes he₂, map_neg, torsion_point_exists, h_torsion_scaled_lattice]
    have hza : c₁ * combined_index_map p v (f.τ a) ∉ Λ₁.lattice := by
      rw [← kernel_equals_lattice hF h_lambda1, ← torsion_point_exists]
      exact fun h₀ => fatou_component (he₁.1 (h₀.trans (map_zero e₁).symm))
    have hzb : c₂ * combined_index_map p (f.S s a *ᵥ v) (f.τ b) ∉ Λ₂.lattice := by
      rw [← kernel_equals_lattice hF def_x, ← h_torsion_scaled_lattice]
      exact fun h₀ => fatou_component (eq_zero_of_mulVec_eq_zero det_bound_divisibility (he₂.1 (h₀.trans (map_zero e₂).symm)))
    obtain ⟨hna, hPa⟩ := nonzero_image_off_lattice hF h_lambda1 hza
    obtain ⟨hnb, hPb⟩ := nonzero_image_off_lattice hF def_x hzb
    obtain ⟨h', height_invariance_under_field_embedding⟩ := nonsingular_preserved_under_curve_map (τ : ℂ →+* ℂ) h hna
    rw [hPa, hPb, height_invariance_under_field_embedding, Point.neg_some]
    rcases Y_eq_of_X_eq h'.1 hnb.1 (hX v) with hy | hy
    · left
      simp only [Point.some.injEq]
      exact ⟨hX v, hy⟩
    · right
      simp only [Point.some.injEq]
      exact ⟨hX v, hy⟩
  obtain ⟨U, hU, hMU⟩ := matrix_factorization_finite_set_holds p {1, -1} (torsion_embedding_matrix e₁ e₂
      (point_map_of_curve_eq (τ : ℂ →+* ℂ) h)) (f.S s a) (by omega) (Finset.card_le_two.trans (by norm_num))
    fun v => (pm_intertwining_2 v).elim (fun e => ⟨1, by simp, by simpa using e⟩)
      (fun e => ⟨-1, by simp, by simpa [neg_mulVec] using e⟩)
  have hε : ∀ ε : ZMod p, U = ε • 1 → ∀ v,
      point_map_of_curve_eq (τ : ℂ →+* ℂ) h (shift_vector h_cubic_bound_8 Λ₁ (c₁ * combined_index_map p v (f.τ a))) =
        shift_vector weight_bracket_coefficients Λ₂ (c₂ * combined_index_map p ((ε • f.S s a) *ᵥ v) (f.τ b)) := by
    intro ε hεU v
    rw [← torsion_point_exists, ← h_torsion_scaled_lattice, ← isomorphism_matrix_commutes he₂, hMU, hεU, smul_mul_assoc, one_mul]
  rcases Finset.mem_insert.1 hU with hU | hU
  · exact ⟨1, Or.inl rfl, hε 1 (by rw [hU, one_smul])⟩
  · exact ⟨-1, Or.inr rfl, hε (-1) (by rw [Finset.mem_singleton.1 hU, neg_one_smul])⟩

end valuation_height_bounds_4.entropy_structure
