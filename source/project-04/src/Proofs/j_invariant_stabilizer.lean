module
public import Proofs.modular_invariant_axioms
public import Proofs.stabilizer_generators
public import Proofs.eisenstein_j_invariant_values

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal

private lemma j_invariant_involution {c : ℕ} (hc : c = 0 ∨ c = 1728) : modular_j_invariant_ratio (special_point_in_upper_half_plane c) = c := by
  rcases hc with rfl | rfl
  · have h : special_point_in_upper_half_plane 0 = UpperHalfPlane.ρ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [special_point_in_upper_half_plane, UpperHalfPlane.ρ]
    rw [h, j_invariant_vanishes_at_rho]
    simp
  · have h : special_point_in_upper_half_plane 1728 = UpperHalfPlane.I := by simp [special_point_in_upper_half_plane]
    rw [h, equals_1728]
    norm_num

theorem j_invariant_sl2_orbit (hF : j_invariant_surjective_equiv) {τ : ℍ} {c : ℕ} (hc : c = 0 ∨ c = 1728)
    (hτ : modular_j_invariant_ratio τ = c) : ∃ g : SL(2, ℤ), τ = g • special_point_in_upper_half_plane c := by
  obtain ⟨g, hg⟩ := (hF.2 (special_point_in_upper_half_plane c) τ).1 (by rw [j_invariant_involution hc, hτ])
  exact ⟨g, hg.symm⟩

private lemma kernel_card_bound {p : ℕ} [Fact p.Prime]
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) (hM : M ≠ 0) :
    (Finset.univ.filter fun a : Fin 2 → ZMod p => M.mulVec a = 0).card ≤ p := by
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hM (Matrix.ext h)
  have key : ∀ a b : Fin 2 → ZMod p, M.mulVec a = 0 → M.mulVec b = 0 →
      M i j * (a j - b j) = -(M i (1 - j) * (a (1 - j) - b (1 - j))) := by
    intro a b ha hb
    have h1 := congrFun ha i
    have h2 := congrFun hb i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at h1 h2
    fin_cases j <;> simp <;> linear_combination h1 - h2
  calc (Finset.univ.filter fun a : Fin 2 → ZMod p => M.mulVec a = 0).card
      ≤ (Finset.univ : Finset (ZMod p)).card := by
        refine Finset.card_le_card_of_injOn (fun a => a (1 - j)) (fun _ _ => Finset.mem_univ _) ?_
        intro a ha b hb hab
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
        have hj : a j = b j := by
          have := key a b ha hb
          rw [show a (1 - j) - b (1 - j) = 0 from sub_eq_zero.2 hab, mul_zero, neg_zero] at this
          exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hij)
        funext x
        fin_cases j <;> fin_cases x <;> simp_all
    _ = p := by simp [ZMod.card]

private lemma stabilizer_conjugation_valuation_height_bounds_5 (c : ℕ) (g U : SL(2, ℤ))
    (hU : U • (g • special_point_in_upper_half_plane c) = g • special_point_in_upper_half_plane c) :
    ∃ U₀ ∈ stabilizer_generators c, U = g * U₀ * g⁻¹ := by
  refine ⟨g⁻¹ * U * g, (stabilizer_characterization_valuation_height_bounds_5 c _).1 ?_, by group⟩
  rw [mul_smul, mul_smul, hU, inv_smul_smul]

theorem stabilizer_avoids_reduction {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (c : ℕ) (g : SL(2, ℤ))
    (h : SL(2, ZMod p)) (hh : ∀ U : SL(2, ℤ), U • (g • special_point_in_upper_half_plane c) = g • special_point_in_upper_half_plane c →
      U.1.map ((↑) : ℤ → ZMod p) ≠ h.1) :
    ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ U : SL(2, ℤ), U • (g • special_point_in_upper_half_plane c) = g • special_point_in_upper_half_plane c →
      (h⁻¹).1.mulVec a ≠ (U.1.map ((↑) : ℤ → ZMod p)).mulVec a := by
  classical
  set φ := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod p)) with hφ
  have h_has_good_limit_4 : ∀ U : SL(2, ℤ), (φ U).1 = U.1.map ((↑) : ℤ → ZMod p) := fun U => by
    simp [hφ, Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply]
  set S : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    (stabilizer_generators c).image fun U₀ => (g * U₀ * g⁻¹).1.map ((↑) : ℤ → ZMod p) with hS
  have h_encard_le_card : S.card ≤ 6 := Finset.card_image_le.trans (stabilizer_card_le_six c)
  have image_in_v : ∀ U : SL(2, ℤ), U • (g • special_point_in_upper_half_plane c) = g • special_point_in_upper_half_plane c →
      U.1.map ((↑) : ℤ → ZMod p) ∈ S := by
    intro U hU
    obtain ⟨U₀, hU₀, rfl⟩ := stabilizer_conjugation_valuation_height_bounds_5 c g U hU
    exact Finset.mem_image_of_mem _ hU₀
  have kernel_nonzero : ∀ N ∈ S, (h⁻¹).1 - N ≠ 0 := by
    intro N hN house_zero_eq_zero_house_function_and_theta_polynomials
    obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.1 hN
    set U := g * U₀ * g⁻¹ with submatrix_def
    have h_fixing_subgroup_action : U • (g • special_point_in_upper_half_plane c) = g • special_point_in_upper_half_plane c := by
      rw [submatrix_def, mul_smul, mul_smul, inv_smul_smul, (stabilizer_characterization_valuation_height_bounds_5 c U₀).2 hU₀]
    have hUinv : U⁻¹ • (g • special_point_in_upper_half_plane c) = g • special_point_in_upper_half_plane c := by
      rw [inv_smul_eq_iff, h_fixing_subgroup_action]
    have approx_implies_eq : φ U = h⁻¹ := Subtype.ext (by rw [h_has_good_limit_4]; exact (sub_eq_zero.1 house_zero_eq_zero_house_function_and_theta_polynomials).symm)
    refine hh U⁻¹ hUinv ?_
    rw [← h_has_good_limit_4, map_inv, approx_implies_eq, inv_inv]
  set B : Finset (Fin 2 → ZMod p) :=
    S.biUnion fun N => Finset.univ.filter fun a => ((h⁻¹).1 - N).mulVec a = 0 with hB
  have card_b_le_g : B.card ≤ 6 * p :=
    (Finset.card_biUnion_le_card_mul _ _ p fun N hN =>
      kernel_card_bound _ (kernel_nonzero N hN)).trans (Nat.mul_le_mul_right p h_encard_le_card)
  have hlt : (insert 0 B).card < (Finset.univ : Finset (Fin 2 → ZMod p)).card := by
    have h1 := Finset.card_insert_le (0 : Fin 2 → ZMod p) B
    have h2 : (Finset.univ : Finset (Fin 2 → ZMod p)).card = p * p := by
      simp [Finset.card_univ, ZMod.card, sq]
    rw [h2]
    nlinarith
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  rw [Finset.mem_insert, not_or] at ha
  refine ⟨a, ha.1, fun U hU heq => ha.2 ?_⟩
  refine Finset.mem_biUnion.2 ⟨_, image_in_v U hU, ?_⟩
  rw [Finset.mem_filter, Matrix.sub_mulVec, heq, sub_self]
  exact ⟨Finset.mem_univ _, rfl⟩

end valuation_height_bounds_4
