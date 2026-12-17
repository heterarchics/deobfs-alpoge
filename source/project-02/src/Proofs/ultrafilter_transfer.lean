import Proofs.valuation_derivation_data
import Proofs.ultraproduct_reduction_compat

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data

namespace ultraproduct_transfer_2

theorem loc_scale {Ω : Type} [Field Ω] {μ ν ν' a b a' b' G : Ω} {k k' : ℕ} (m : μ ≠ 0) (n : ν ≠ 0) (n' : ν' ≠ 0) :
    1 * ((μ ^ k * ν * a) ^ k' * (ν' * b') ^ k) = G * ((ν * b) ^ k' * (μ ^ k' * ν' * a') ^ k) ↔
      1 * (a ^ k' * b' ^ k) = G * (b ^ k' * a' ^ k) := by
  rw [← mul_right_inj' (a := μ ^ (k * k') * ν ^ k' * ν' ^ k) (b := 1 * (a ^ k' * b' ^ k)) (by positivity)]
  refine Eq.congr ?_ ?_ <;> ring

variable {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
  {n₁ n₂ n₃ n₄ k k' : ℕ} {A : ∀ n, Fin n₁ → L n} {B : ∀ n, Fin n₂ → L n} {A' : ∀ n, Fin n₃ → L n}
  {B' : ∀ n, Fin n₄ → L n}

theorem val_tendsto_inf (hl : ultraproduct_ring_homomorphism 𝒰 ℓ) {b : ∀ n, Set (L n)} (h : ∀ n, Le (b n) k k' 1 (A n) (B n) (A' n) (B' n)) :
    Le {G | ∃ w, G = ℓ w ∧ ∀ᶠ n in 𝒰, w n ∈ b n} k k' 1 (fun i => ℓ fun n => A n i) (fun i => ℓ fun n => B n i)
      (fun i => ℓ fun n => A' n i) (fun i => ℓ fun n => B' n i) := by
  choose j i G h1 h2 using h
  obtain ⟨⟨j₀, i₀⟩, e⟩ : ∃ c, ∀ᶠ n in 𝒰, (j n, i n) = c :=
    Ultrafilter.eventually_exists_iff.1 (.of_forall fun n => ⟨_, rfl⟩)
  refine ⟨j₀, i₀, fun a c => ⟨ℓ fun n => G n a c, ⟨_, rfl, .of_forall fun n => h1 n a c⟩, ?_⟩⟩
  simp only [one_mul, ← map_pow, ← map_mul] at h2 ⊢
  refine (ultraproduct_reduction_compatibility.map_eq_iff_x hl).2 (e.mono fun n e => ?_)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact h2 n a c

theorem up (hl : ultraproduct_ring_homomorphism 𝒰 ℓ) {b : ∀ n, Set (L n)} {c : Set Ω} (hc : ∀ w, ℓ w ∈ c → ∀ᶠ n in 𝒰, w n ∈ b n)
    (h : Le c k k' 1 (fun i => ℓ fun n => A n i) (fun i => ℓ fun n => B n i) (fun i => ℓ fun n => A' n i)
      (fun i => ℓ fun n => B' n i)) : ∃ n, Le (b n) k k' 1 (A n) (B n) (A' n) (B' n) := by
  obtain ⟨j, i, h⟩ := h
  have : ∀ a c, ∀ᶠ n in 𝒰, ∃ G ∈ b n, 1 * (A n a ^ k' * B' n c ^ k) = G * (B n j ^ k' * A' n i ^ k) := fun a c => by
    obtain ⟨G, g1, g2⟩ := h a c
    obtain ⟨G, rfl⟩ := hl.1 G
    simp only [one_mul, ← map_pow, ← map_mul] at g2 ⊢
    filter_upwards [hc G g1, (ultraproduct_reduction_compatibility.map_eq_iff_x hl).1 g2] with n u v using ⟨_, u, v⟩
  obtain ⟨n, hn⟩ := (eventually_all.2 fun a => eventually_all.2 (this a)).exists
  exact ⟨n, j, i, hn⟩

theorem trans {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {x y z : Ω} (h : IsAlgebraic K⟮x⟯ y)
    (h' : IsAlgebraic K⟮y⟯ z) : IsAlgebraic K⟮x⟯ z := by
  have le : K⟮y⟯ ≤ (algebraicClosure K⟮x⟯ Ω).restrictScalars K := adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 h)
  have : IsAlgebraic (algebraicClosure K⟮x⟯ Ω) z :=
    h'.ringHom_of_comp_eq (inclusion le).toRingHom (RingHom.id Ω) (RingHom.injective _) rfl
  exact this.restrictScalars _

end ultraproduct_transfer_2

open ultraproduct_reduction_compatibility ultraproduct_transfer_2 in
theorem prop_level_2_implies_main_result (h : prop_level_18) : ultraproduct_valuation_hierarchy.bounded_height_number_field_structure := by
  classical
  intro Φ Φ'
  by_contra! H
  choose E L _ _ _ _ _ d S S' g g' le β hβ no using fun n : ℕ => H ⟨n.factorial, n.factorial_pos⟩
  let 𝒰 := hyperfilter ℕ
  obtain ⟨⟨K, _, e, he⟩, -⟩ := pole_instance.charzero_transfer 𝒰 E
  obtain ⟨⟨Ω, _, ℓ, hl⟩, m⟩ := pole_instance.charzero_transfer 𝒰 L
  obtain ⟨c0, ψ, hψ⟩ := m E K Ω e ℓ (fun k => algebraMap _ _) he hl
  have := c0 fun _ => inferInstance
  let _ := ψ.toAlgebra
  have := h.ultraprod_alg_closure 𝒰 E K e he fun _ => inferInstance
  obtain ⟨δ, hδ⟩ := h.derivation_lift 𝒰 E L K Ω e ℓ he hl hψ d
  have key : ∀ (Φ : presentation_data_field_extension_valuation) (S : ∀ n, derivation_data_structure Φ (d n)) (T : derivation_data_structure Φ δ), (∀ n, adjoin (E n) (specialization_set (S n).q) = ⊤) →
      ultrafilter_limit_point 𝒰 ℓ (fun n => (S n).q) T.q → ∃ (N : ℕ) (x : ∀ n, L n) (s : Finset Ω), δ (ℓ x) ≠ 0 ∧
        specialization_set T.q ⊆ adjoin K (s : Set Ω) ∧ (∀ z ∈ s, IsAlgebraic K⟮ℓ x⟯ z) ∧ ∀ᶠ n in 𝒰, Transcendental (E n) (x n) ∧
          FiniteDimensional (E n)⟮x n⟯ (L n) ∧ finrank (E n)⟮x n⟯ (L n) ≤ N := fun Φ S T g lim => by
    obtain ⟨O, u, N, h_aeval_in_o, hO⟩ := h.entropy_structure_2 Φ _ T.smooth
    obtain ⟨x, x1, C0prime_lower_bound, -, s, n0_cubed_le_n, delta_le_v0_times_2T⟩ := hO K Ω δ T h_aeval_in_o
    obtain ⟨x, rfl⟩ := hl.1 x
    refine ⟨N, x, s, C0prime_lower_bound, n0_cubed_le_n, delta_le_v0_times_2T, ?_⟩
    filter_upwards [(lim.1 O).1 h_aeval_in_o, (lim.2 _ _).1 x1] with n a b
    obtain ⟨y, parameter_y_at_least_one, y2, h_zero_set_cover, -⟩ := hO _ _ _ (S n) a
    obtain rfl := floor_div_unique b parameter_y_at_least_one
    exact ⟨(h.h_factor _ _ _ _ y2).1, h_zero_set_cover (g n)⟩
  obtain ⟨T, lim, A_component, auxiliary_expr_a23⟩ := h.derivation_solution_lift 𝒰 E L K Ω e ℓ he hl hψ Φ d δ S hδ
  obtain ⟨T', lim', h_limit_exists, limit_result⟩ := h.derivation_solution_lift 𝒰 E L K Ω e ℓ he hl hψ Φ' d δ S' hδ
  obtain ⟨N, x, s, x0, s1, s2, ev⟩ := key Φ S T g lim
  obtain ⟨N', x', s', -, s1', s2', eval2_vanishing_specialized⟩ := key Φ' S' T' g' lim'
  obtain ⟨tr, sub⟩ := h.h_factor K Ω δ _ x0
  have alg : IsAlgebraic K⟮ℓ x⟯ (ℓ x') := by
    have : ∀ n, ∃ G : MvPolynomial (Fin 2) (E n), (G ≠ 0 ∧ G.totalDegree ≤ 2 * max N N') ∧ ((∀ j,
        Transcendental (E n) (![x, x'] j n) ∧ FiniteDimensional (E n)⟮![x, x'] j n⟯ (L n) ∧
        finrank (E n)⟮![x, x'] j n⟯ (L n) ≤ max N N') → MvPolynomial.aeval (fun j => ![x, x'] j n) G = 0) := fun n => by
      by_cases c : ∀ j, Transcendental (E n) (![x, x'] j n) ∧ FiniteDimensional (E n)⟮![x, x'] j n⟯ (L n) ∧
        finrank (E n)⟮![x, x'] j n⟯ (L n) ≤ max N N'
      · obtain ⟨G, a1, a2, a3⟩ := pole_instance.integral_degree_bound_2 _ _ _ _ c
        exact ⟨G, ⟨a1, a2⟩, fun _ => a3⟩
      · exact ⟨1, ⟨one_ne_zero, by simp⟩, fun c' => (c c').elim⟩
    choose G g1 g2 using this
    obtain ⟨G', a1, -, -, a_le_t_minus_invR_times_J_with_Q⟩ := pole_instance.fin_two_finiteness 𝒰 E L K Ω e ℓ he hl hψ _ G g1
    refine ((pole_instance.transc_deg_bound K Ω 0 (fun i => ℓ (![x, x'] i)) G').2 0 tr).1 a1 ((a_le_t_minus_invR_times_J_with_Q _).trans ((hl.2 _).2 ?_)) 1
    filter_upwards [ev, eval2_vanishing_specialized] with n a b
    exact g2 n (Fin.forall_fin_two.2 ⟨⟨a.1, a.2.1, a.2.2.trans (le_max_left _ _)⟩, b.1, b.2.1,
      b.2.2.trans (le_max_right _ _)⟩)
  obtain ⟨M, d₀, fn, sM, hd⟩ := sub (s ∪ s') fun z hz => (Finset.mem_union.1 hz).elim (s2 z) fun a => trans alg (s2' z a)
  rw [Finset.coe_union, Set.union_subset_iff] at sM
  obtain ⟨R, ν, n0, valuation_module, growth_factor_expr⟩ := h.dual_extension K Ω Φ δ T M d₀ _ (s1.trans (adjoin_le_iff.2 sM.1)) hd
  obtain ⟨R', ν', h_nonzero_cond, h_ring_extension_2, h_last_7⟩ := h.dual_extension K Ω Φ' δ T' M d₀ _ (s1'.trans (adjoin_le_iff.2 sM.2)) hd
  obtain ⟨U, hU, hq⟩ := pole_instance.valuation_subring_data 𝒰 L Ω ℓ β hl hβ
  have main := h.submodule_weight_bounds_2 K M Φ Φ' d₀ R R' (fun O hO => by
    obtain ⟨P, p1, p2⟩ := h.valuation_subring_limit_membership_2 𝒰 E L K Ω e ℓ he hl hψ (fun _ => inferInstance) this M fn O hO
    obtain ⟨j, i, c⟩ := val_tendsto_inf hl fun n => le n (P n) (p1 n)
    simp only [← A_component, ← auxiliary_expr_a23, ← h_limit_exists, ← limit_result, valuation_module, growth_factor_expr, h_ring_extension_2, h_last_7, loc_scale x0 n0 h_nonzero_cond] at c
    refine ⟨j, i, fun a b => ?_⟩
    obtain ⟨_, ⟨w, rfl, period_matrix_col0⟩, between_points_inequality⟩ := c a b
    by_cases z : R.B j ^ Φ'.k * R'.A i ^ Φ.k = 0
    · refine ⟨0, zero_mem _, Subtype.ext ?_⟩
      have := congrArg Subtype.val z
      push_cast at this ⊢
      rw [between_points_inequality, this, mul_zero, zero_mul]
    · refine ⟨_, p2 _ w ?_ period_matrix_col0, (div_mul_cancel₀ _ z).symm⟩
      have : ((R.B j ^ Φ'.k * R'.A i ^ Φ.k : M) : Ω) ≠ 0 := by simpa using z
      push_cast at this ⊢
      rw [between_points_inequality, mul_div_cancel_right₀ _ this]) (U.comap (algebraMap M Ω)) fun q => by
    rw [ValuationSubring.mem_comap, map_ratCast, Rat.cast_def, div_eq_mul_inv]
    exact mul_mem (intCast_mem U q.num) (hq q.den)
  refine (up hl (c := U) (fun w hw => ?_) ?_).elim no
  · obtain ⟨N, hN⟩ := (hU w).1 hw
    filter_upwards [hN, (eventually_ge_atTop (N : ℕ)).filter_mono Nat.hyperfilter_le_atTop] with n a b
    obtain ⟨c, hc⟩ : N ∣ ⟨n.factorial, n.factorial_pos⟩ := PNat.dvd_iff.2 (Nat.dvd_factorial N.2 b)
    exact hc ▸ (hβ n).mono _ _ a
  · obtain ⟨j, i, c⟩ := main
    refine ⟨j, i, fun a b => ?_⟩
    obtain ⟨G, g1, g2⟩ := c a b
    simp only [← A_component, ← auxiliary_expr_a23, ← h_limit_exists, ← limit_result, valuation_module, growth_factor_expr, h_ring_extension_2, h_last_7, loc_scale x0 n0 h_nonzero_cond]
    exact ⟨G, g1, by exact_mod_cast g2⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
