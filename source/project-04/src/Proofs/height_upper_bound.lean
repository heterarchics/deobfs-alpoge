module
public import Proofs.torsion_bound_weierstrass
import Proofs.valuation_root_automorphism
import Proofs.sl2z_valuation_bound
import Proofs.eisenstein_weierstrass_rho
import Proofs.intermediate_field_valuation
import Proofs.valuation_height_one_primes
import Proofs.height_extension_invariance

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical
private lemma valuation_bounded_by_one_j_invariant_torsion {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {x : L} (h : 0 ≤ valuation_log_at w x) : w.valuation L x ≤ 1 := by
  have h' : WithZero.log (w.valuation L x) ≤ 0 := by
    unfold valuation_log_at at h
    linarith
  simpa using WithZero.le_exp_of_log_le h'

private lemma positive_of_valuation_lt_one {L : Type} [Field L] [NumberField L]
    {w : HeightOneSpectrum (𝓞 L)} {x : L} (hx : x ≠ 0) (h : w.valuation L x < 1) :
    0 < valuation_log_at w x := by
  have fatou_component : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hl : WithZero.log (w.valuation L x) < 0 :=
    (WithZero.log_lt_iff_lt_exp fatou_component).2 (by simpa using h)
  unfold valuation_log_at
  omega

private lemma ring_hom_equality_on_generator {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    {x : F} (hx : IntermediateField.adjoin ℚ {x} = ⊤) {a b : F →+* L} (h : a x = b x) : a = b := by
  let e := (IntermediateField.topEquiv (F := ℚ) (E := F)).toAlgHom
  have key : a.toRatAlgHom.comp e = b.toRatAlgHom.comp e := by
    refine IntermediateField.algHom_ext_of_eq_adjoin ℚ hx.symm ?_
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact h
  ext y
  exact congrArg (fun φ => φ ⟨y, IntermediateField.mem_top⟩) key

private lemma height_lower_bound_in_subfield {L : Type} [Field L] [NumberField L] (E : IntermediateField ℚ L)
    {w : HeightOneSpectrum (𝓞 L)} {l d : ℕ} (hl : l.Prime) (hE : finrank ℚ E ≤ d ^ 2) (hd : 0 < d)
    {y : L} (hy : y ∈ E) (hpos : 0 < valuation_log_at w y) :
    (valuation_log_at w (l : L) : ℝ) / d ^ 2 ≤ valuation_log_at w y := by
  have h1 : (valuation_log_at w (l : L) : ℝ) ≤ (finrank ℚ E : ℝ) * valuation_log_at w y := by
    exact_mod_cast valuation_bound_for_intermediate_field E hl hy hpos
  have h2 : (finrank ℚ E : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hE
  have h3 : (0 : ℝ) < valuation_log_at w y := by exact_mod_cast hpos
  have modular_difference_expression_derivative : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  rw [div_le_iff₀ modular_difference_expression_derivative]
  nlinarith
theorem height_sum_upper_bound_weierstrass (h_remaining_13 : main_height_inequality_statement_j_invariant_torsion) {F : Type} [Field F] [NumberField F]
    {W : WeierstrassCurve F} {p d : ℕ} [Fact p.Prime] {L : Type} [Field L] [NumberField L]
    (f : Frame W p L) (hW : good_reduction_condition_j_invariant_torsion W p) (hd : finrank ℚ F ≤ d) (hp : 10 ^ 40 ≤ p)
    {a b : F →+* L} (hab : a ≠ b) {ψ : Matrix (Fin 2) (Fin 2) (ZMod p)} (hψ : ψ.det ≠ 0)
    (h_property_5 : modular_matrix_vanishing ψ (f.τ a) (f.τ b)) (Z : Finset (HeightOneSpectrum (𝓞 L)))
    (r : HeightOneSpectrum (𝓞 L) → ℕ)
    (morphism_evaluation_at_points : ∀ w ∈ Z, (r w).Prime ∧ w.valuation L (r w : L) < 1 ∧ valuation_log_at w (6 * p : L) = 0 ∧
      0 ≤ valuation_log_at w (a (j_invariant_variant W)) ∧ ∃ s : L ≃ₐ[ℚ] L,
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp a = b ∧
          ((f.S s a).adjugate * ψ).trace = 0) :
    (∑ w ∈ Z, (valuation_log_at w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
      16 * 10 ^ 30 * d ^ 2 * (2 * ht (j_invariant_variant W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨hΔ, preservation, hadj, -⟩ := hW
  have hF : 0 < finrank ℚ F := Module.finrank_pos
  have moller_character_formula : 0 < d := hF.trans_le hd
  have h_exists_f : finrank ℚ F ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hd 2
  have hj0 := weierstrass_invariant_j_nonzero hΔ preservation
  have h_j_not_1728 := weierstrass_invariant_j_ne_1728 hΔ preservation
  have h_aj_ne_zero : a (j_invariant_variant W) ≠ 0 := (map_ne_zero a).2 hj0
  have h_a_ne_1728 : a (j_invariant_variant W) ≠ 1728 := by
    intro h
    apply h_j_not_1728
    apply a.injective
    rw [h, map_ofNat]
  have h_b_eq_2 : b (j_invariant_variant W) ≠ 0 := (map_ne_zero b).2 hj0
  have h_b_ne_1728 : b (j_invariant_variant W) ≠ 1728 := by
    intro h
    apply h_j_not_1728
    apply b.injective
    rw [h, map_ofNat]
  have hab' : a (j_invariant_variant W) ≠ b (j_invariant_variant W) := fun h => hab (ring_hom_equality_on_generator hadj h)
  have hG := h_remaining_13 L f.ι p ![f.τ a, f.τ b] ![a (j_invariant_variant W), b (j_invariant_variant W)] ![f.ξ a, f.ξ b] ψ Z
    (fun w => (valuation_log_at w (r w : L) : ℝ) / d ^ 2) hp ?_ hab' hψ h_property_5 ?_
  rotate_left
  · intro i
    fin_cases i
    · exact ⟨f.invariant a, h_aj_ne_zero, h_a_ne_1728, f.eq_scaled_weierstrass a⟩
    · exact ⟨f.invariant b, h_b_eq_2, h_b_ne_1728, f.eq_scaled_weierstrass b⟩
  · intro w hw
    obtain ⟨hr, hrv, reduction_coordinate_height_dichotomy, h_nilpotent, s, hs, hcomp, pred_trace⟩ := morphism_evaluation_at_points w hw
    obtain ⟨E, h_root_set, h_b_le_e, hE⟩ := exists_small_intermediate_field a b (j_invariant_variant W)
    have disc_formula : finrank ℚ E ≤ d ^ 2 := hE.trans h_exists_f
    have hbs : b (j_invariant_variant W) = s (a (j_invariant_variant W)) := by rw [← hcomp]; rfl
    have hint : w.valuation L (a (j_invariant_variant W)) ≤ 1 := valuation_bounded_by_one_j_invariant_torsion h_nilpotent
    have hpos : 0 < valuation_log_at w (a (j_invariant_variant W) - b (j_invariant_variant W)) := by
      refine positive_of_valuation_lt_one (sub_ne_zero.2 hab') ?_
      rw [← Valuation.map_neg, neg_sub, hbs]
      exact hs _ hint
    refine ⟨reduction_coordinate_height_dichotomy, h_nilpotent, ?_, ?_, ?_, ⟨f.S s a, ?_, pred_trace, ?_⟩⟩
    · have := valuation_positive_for_integral_prime (L := L) hr.ne_zero hrv
      have : (0 : ℝ) < valuation_log_at w (r w : L) := by exact_mod_cast this
      positivity
    · exact height_lower_bound_in_subfield E hr disc_formula moller_character_formula (sub_mem h_root_set h_b_le_e) hpos
    · intro c hc hcpos
      have h_ce_upper : c ∈ E := by
        rcases hc with rfl | rfl
        · exact zero_mem E
        · simp
      exact height_lower_bound_in_subfield E hr disc_formula moller_character_formula (sub_mem h_root_set h_ce_upper) hcpos
    · exact automorphism_fixes_primitive_root f.root reduction_coordinate_height_dichotomy hs (f.det s a)
    · intro k v fatou_component
      have hact := f.galois_action_on_frame_coordinates s a k v
      rw [hcomp] at hact
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hact]
      exact hs _ (valuation_bound_for_j_invariant f.ι f.root reduction_coordinate_height_dichotomy (f.invariant a) h_nilpotent fatou_component
        (f.eq_scaled_weierstrass a k v))
  have hypotheses_imply_all_satisfying : ht (a (j_invariant_variant W)) = ht (j_invariant_variant W) := by
    let := a.toAlgebra
    exact height_invariant_under_extension (j_invariant_variant W)
  have product_valuation_bound_relation_valuation_construction : ht (b (j_invariant_variant W)) = ht (j_invariant_variant W) := by
    let := b.toAlgebra
    exact height_invariant_under_extension (j_invariant_variant W)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hypotheses_imply_all_satisfying, product_valuation_bound_relation_valuation_construction] at hG
  set deficiency_sum_2 := ∑ w ∈ Z, (valuation_log_at w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal) with h_deficiency_sum
  have hsum : ∑ w ∈ Z, (valuation_log_at w (r w : L) : ℝ) / d ^ 2 * log (Ideal.absNorm w.asIdeal) =
      deficiency_sum_2 / d ^ 2 := by
    rw [h_deficiency_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [hsum] at hG
  have hP : (0 : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hn : (0 : ℝ) < finrank ℚ L := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ L)
  have hD : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  have key : deficiency_sum_2 / finrank ℚ L = (p : ℝ) ^ (1 / 4 : ℝ) / 4 * (deficiency_sum_2 / d ^ 2) / finrank ℚ L *
      (4 * d ^ 2 / (p : ℝ) ^ (1 / 4 : ℝ)) := by
    field_simp
  rw [key]
  calc _ ≤ 4 * 10 ^ 30 * (ht (j_invariant_variant W) + ht (j_invariant_variant W) + log p ^ 3) *
        (4 * d ^ 2 / (p : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
    _ = _ := by ring

end valuation_height_bounds_4.entropy_structure
