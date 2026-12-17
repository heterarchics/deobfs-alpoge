module
public import Proofs.torsion_bound_weierstrass
import Proofs.height_upper_bound
import Proofs.valuation_height_one_primes
import Proofs.height_prime_norm

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem valuation_vanishes_for_coprime_product {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {l p m : ℕ} (hl : l.Prime) (hw : w.valuation L (l : L) < 1) (reduction_coordinate_height_dichotomy : ¬ l ∣ 6 * p) (hm : ¬ l ∣ m) :
    valuation_log_at w (6 * p * m : L) = 0 := by
  have h : ¬ l ∣ 6 * p * m := fun h => (hl.dvd_mul.mp h).elim reduction_coordinate_height_dichotomy hm
  have := valuation_zero_for_coprime_prime hl hw h
  push_cast at this
  exact this

theorem valuation_vanishes_for_coprime_six_p {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {l p : ℕ} (hl : l.Prime) (hw : w.valuation L (l : L) < 1) (reduction_coordinate_height_dichotomy : ¬ l ∣ 6 * p) :
    valuation_log_at w (6 * p : L) = 0 := by
  have := valuation_zero_for_coprime_prime hl hw reduction_coordinate_height_dichotomy
  push_cast at this
  exact this

theorem sum_of_primes_log_bound (hIM : ramified_prime_galois_split) (h_remaining_13 : main_height_inequality_statement_j_invariant_torsion) {F : Type}
    [Field F] [NumberField F] {W : WeierstrassCurve F} {p d : ℕ} [Fact p.Prime] {L : Type} [Field L]
    [NumberField L] (f : Frame W p L) (hW : good_reduction_condition_j_invariant_torsion W p) (hd : finrank ℚ F ≤ d)
    (hp : 10 ^ 40 ≤ p) (Ψ : (F →+* L) → (F →+* L) → Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M : (F →+* L) → (F →+* L) → ℕ)
    (hΨ : ∀ a b, a ≠ b → (Ψ a b).card ≤ 6 * d ^ 2 + 2 ∧
      (∀ ψ ∈ Ψ a b, ψ.det ≠ 0 ∧ modular_matrix_vanishing ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), valuation_log_at w (6 * p * M a b : L) = 0 →
        0 ≤ valuation_log_at w (a (j_invariant_variant W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ a b, ((f.S s a).adjugate * ψ).trace = 0)
    (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime ∧ (l : ℤ) ∣ discr F ∧ ¬ l ∣ 6 * p ∧
      (∀ a b, a ≠ b → ¬ l ∣ M a b) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal → v.valuation F (j_invariant_variant W) ≤ 1) :
    ∑ l ∈ P, log l ≤ (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) *
      (16 * 10 ^ 30 * d ^ 2 * (2 * ht (j_invariant_variant W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)) := by
  classical
  have : IsGalois ℚ L := f.exists_galois_extension_containing_all_shift_preimages
  have kernel_nonzero : Nonempty (F →+* L) := f.embeds
  have : Finite (F →+* L) := finite_ring_hom_number_field (L := L) F
  let : Fintype (F →+* L) := Fintype.ofFinite _
  obtain ⟨T, r, hT, hsum⟩ := finite_places_trivial_outside_finset (L := L) P (fun l hl => (hP l hl).1)
  set C : ℝ := 16 * 10 ^ 30 * d ^ 2 * (2 * ht (j_invariant_variant W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)
  have h_approx_bound_12 : 0 ≤ ht (j_invariant_variant W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_log_le_pj : 0 ≤ log (p : ℝ) :=
    log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have valuation_compat_4 : 0 ≤ C := by positivity
  have h_pow_pos_4 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have v_le_bound_expr : ∀ w, ∃ k : (F →+* L) × (F →+* L) × Matrix (Fin 2) (Fin 2) (ZMod p), w ∈ T →
      k.1 ≠ k.2.1 ∧ k.2.2 ∈ Ψ k.1 k.2.1 ∧ ∃ s : L ≃ₐ[ℚ] L,
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp k.1 = k.2.1 ∧
          ((f.S s k.1).adjugate * k.2.2).trace = 0 := by
    intro w
    by_cases hw : w ∈ T
    · obtain ⟨h_aeval_in_p, hrw⟩ := hT w hw
      obtain ⟨hl, hdisc, h_disc_bound, w_bound, degree_bound_eq_3⟩ := hP _ h_aeval_in_p
      obtain ⟨s, a, hs, homogeneous_component_preserved_under_move⟩ := hIM F L (r w) w kernel_nonzero hl hdisc hrw
      have hab : a ≠ (s : L →+* L).comp a := fun h => homogeneous_component_preserved_under_move h.symm
      obtain ⟨ψ, hψ, pred_trace⟩ := (hΨ a _ hab).2.2 w s
        (valuation_vanishes_for_coprime_product hl hrw h_disc_bound (w_bound _ _ hab)) (nonneg_under_ring_hom a hrw degree_bound_eq_3) hs rfl
      exact ⟨(a, (s : L →+* L).comp a, ψ), fun _ => ⟨hab, hψ, s, hs, rfl, pred_trace⟩⟩
    · obtain ⟨a⟩ := kernel_nonzero
      exact ⟨(a, a, 0), fun h => absurd h hw⟩
  choose κ hκ using v_le_bound_expr
  have last_component_3 : ∀ k ∈ T.image κ, (∑ w ∈ T with κ w = k,
      (valuation_log_at w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ C := by
    intro k hk
    obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hab, hψ, -⟩ := hκ w₀ hw₀
    obtain ⟨det_bound_divisibility, third_component_7⟩ := (hΨ _ _ hab).2.1 _ hψ
    refine height_sum_upper_bound_weierstrass h_remaining_13 f hW hd hp hab det_bound_divisibility third_component_7 _ r ?_
    intro w hw
    obtain ⟨h_w_mem_t, h_nk_plus_k_bound⟩ := Finset.mem_filter.mp hw
    obtain ⟨h_aeval_in_p, hrw⟩ := hT w h_w_mem_t
    obtain ⟨hl, -, h_disc_bound, -, degree_bound_eq_3⟩ := hP _ h_aeval_in_p
    have hw' := hκ w h_w_mem_t
    rw [h_nk_plus_k_bound] at hw'
    obtain ⟨-, -, s, hs, hsab, pred_trace⟩ := hw'
    exact ⟨hl, hrw, valuation_vanishes_for_coprime_six_p hl hrw h_disc_bound, nonneg_under_ring_hom _ hrw degree_bound_eq_3, s, hs, hsab, pred_trace⟩
  have h_orbit_card_eq : ((T.image κ).card : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) := by
    set U := (Finset.univ : Finset ((F →+* L) × (F →+* L))).filter (fun index_map_fin2_to_fin7 => index_map_fin2_to_fin7.1 ≠ index_map_fin2_to_fin7.2)
    have hsub : T.image κ ⊆ U.biUnion (fun index_map_fin2_to_fin7 => (Ψ index_map_fin2_to_fin7.1 index_map_fin2_to_fin7.2).image (fun ψ => (index_map_fin2_to_fin7.1, index_map_fin2_to_fin7.2, ψ))) := by
      intro k hk
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hab, hψ, -⟩ := hκ w hw
      rw [Finset.mem_biUnion]
      exact ⟨((κ w).1, (κ w).2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩,
        Finset.mem_image.mpr ⟨_, hψ, rfl⟩⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul U _ (6 * d ^ 2 + 2)
      (fun index_map_fin2_to_fin7 hab => Finset.card_image_le.trans (hΨ _ _ (Finset.mem_filter.mp hab).2).1))
    have hhom : Fintype.card (F →+* L) ≤ finrank ℚ F := by
      rw [← Nat.card_eq_fintype_card]
      exact card_ring_hom_le_finrank (L := L) F
    have hU : U.card ≤ finrank ℚ F ^ 2 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, Fintype.card_prod, sq]
      exact Nat.mul_le_mul hhom hhom
    have h2 : (T.image κ).card ≤ finrank ℚ F ^ 2 * (6 * d ^ 2 + 2) :=
      h1.trans (Nat.mul_le_mul_right _ hU)
    exact_mod_cast h2
  have log_bound : ∑ l ∈ P, log (l : ℝ) =
      (∑ w ∈ T, (valuation_log_at w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L := by
    rw [hsum, mul_div_cancel_left₀ _ h_pow_pos_4.ne']
  rw [log_bound, ← Finset.sum_fiberwise_of_maps_to (g := κ) (t := T.image κ)
    (fun w hw => Finset.mem_image_of_mem κ hw), Finset.sum_div]
  calc _ ≤ ∑ k ∈ T.image κ, C := Finset.sum_le_sum last_component_3
    _ = (T.image κ).card * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h_orbit_card_eq valuation_compat_4

end valuation_height_bounds_4.entropy_structure
