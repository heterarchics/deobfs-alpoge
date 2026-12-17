module
public import Proofs.simultaneous_vanishing_lift_3
public import Proofs.weighted_homogeneous_span

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
open MvPolynomial bounded_height_framework_2.V.primcodable_structure Fintype

variable {g M s : ℕ} (T : ConeData g M) (f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (Δ : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (hf : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.action_2 d)
  (hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f))
  (h_separation_6 : ∀ α i, T.cone.eqn α i ∈ Set.range f)
  (hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α)
  (h_det_formula : ∀ α, (Matrix.of fun i j : T.cone.bound α =>
    pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ α)
  (h_deformation : ∀ α j, Δ α * f j ∈ Ideal.span (Set.range (T.cone.eqn α)))

def cone_extension_by_span : Cone :=
  { T.cone with
    I := Ideal.span (Set.range f)
    adjusted_value := fun G hG m => bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.weighted_homogeneous_component_in_span _ f hf hG m
    integral := hq
    in_ring := fun α i => Ideal.subset_span (h_separation_6 α i)
    Δ := Δ
    weighted_homogeneous := fun α => by
      obtain ⟨n, hn, h⟩ := hΔ α
      obtain ⟨m, hm⟩ := T.cone.weighted_homogeneous α
      refine ⟨m, fun d hd => hm ?_⟩
      rw [h, MvPolynomial.coeff_smul, nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) hd
    det_divides_delta := h_det_formula
    span := fun α G hG => by
      have h := h_deformation α
      induction hG using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact h j
      | zero => simp
      | add x y _ _ hx hy =>
        rw [mul_add]
        exact add_mem hx hy
      | smul a x _ hx =>
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ a hx }

theorem cone_extension_evaluation (hI : ∀ j, f j ∈ T.cone.I) :
    (cone_extension_by_span T f Δ hf hq h_separation_6 hΔ h_det_formula h_deformation).is_theta_compatible g M := by
  obtain ⟨hk, theta_equiv, phi_equiv_frame, value, c, hc, finrank_eq_3⟩ := T.some_property
  refine ⟨hk, theta_equiv, phi_equiv_frame, value, c, hc, fun τ hτ => ?_⟩
  obtain ⟨h₁, ⟨α, hα⟩, h₃, h₄⟩ := finrank_eq_3 τ hτ
  have hle : Ideal.span (Set.range f) ≤ T.cone.I := Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hI j)
  refine ⟨fun G hG => h₁ G (hle hG), ⟨α, fun h₀ => hα ?_⟩, h₃, h₄⟩
  obtain ⟨n, -, he⟩ := hΔ α
  rw [he, map_nsmul]
  exact (congrArg (n • ·) h₀).trans (smul_zero n)

private theorem bounded_degree_and_coefficients {σ : Type} {s : ℕ} (k : ℕ) {P : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions s P) :
    P.totalDegree ≤ 2 ^ (s + k) ∧ ∀ a, |P.coeff a| ≤ ((2 ^ (s + k) : ℕ) : ℤ) := by
  have h₂ : 2 ^ s ≤ 2 ^ (s + k) := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  refine ⟨h.1.trans (Nat.lt_two_pow_self.le.trans h₂), fun a => ?_⟩
  have hc : (P.coeff a).natAbs ≤ 2 ^ s := by
    by_cases ha : a ∈ P.support
    · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha).trans h.2
    · rw [notMem_support_iff.mp ha, Int.natAbs_zero]
      exact Nat.zero_le _
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hc.trans h₂

theorem cone_extension_main_bound (h : cone_structure_simultaneous_vanishing_lift T s) (hfb : ∀ j, bounded_height_number_field_conditions s (f j)) (iterate_sum_bound_2 : ∀ α, bounded_height_number_field_conditions s (Δ α))
    (hqb : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧ bounded_univariate_poly_of_mv s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f)) :
    (cone_extension_by_span T f Δ hf hq h_separation_6 hΔ h_det_formula h_deformation).bounded_size_condition (2 ^ (s + dimension_formula_g g)) := by
  choose q hqm h_choose_property h_prod_mem using hqb
  have hsS : s ≤ 2 ^ (s + dimension_formula_g g) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _))
  have hframe : card (derivation_rank_kernel_structure g M) ≤ card (Frame g M) := by
    rw [card_fun]
    exact Nat.le_self_pow (by simp) _
  have h_snd_eq_zero := h.level
  obtain ⟨τ, _, y, hy, -, hι, -⟩ := h.sized
  rw [card_sum, card_sum] at hι
  have hθ : card T.cone.θ ≤ s := by
    rw [card_congr T.theta_equiv]
    omega
  have hΦ : card T.cone.Φ ≤ s := by
    rw [card_congr T.phi_equiv_frame]
    omega
  refine ⟨Finset.univ.image f, q, ?_, ?_, ?_, fun y => ⟨hqm y, h_prod_mem y, (h_choose_property y).1.trans hsS,
    fun k => bounded_degree_and_coefficients _ ((h_choose_property y).2 k)⟩, hθ.trans hsS, (by omega : card T.cone.η ≤ s).trans hsS,
    hΦ.trans hsS, h.main_conjunction_of_bounds.2.2.2.1.trans hsS, fun y => (h.weight y).trans hsS, ?_,
    fun f => bounded_degree_and_coefficients _ (h.triple_from_pair.1 f), fun α => bounded_degree_and_coefficients _ (iterate_sum_bound_2 α), fun α i => ?_⟩
  · show Ideal.span ((Finset.univ.image f : Finset _) : Set (MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)) =
      Ideal.span (Set.range f)
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  · exact Finset.card_image_le.trans ((Finset.card_univ.trans (card_fin s)).le.trans hsS)
  · intro G hG
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hG
    exact bounded_degree_and_coefficients _ (hfb j)
  · change T.cone.k₁ ≤ _
    rw [T.k₁_eq]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
  · obtain ⟨j, hj⟩ := h_separation_6 α i
    have hb := bounded_degree_and_coefficients (dimension_formula_g g) (hfb j)
    rw [hj] at hb
    exact hb

end bounded_height_framework_2.gaussian_theta_transformations.simultaneous_vanishing_lift
