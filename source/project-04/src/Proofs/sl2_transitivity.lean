module
public import Proofs.torsion_bound_weierstrass

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open valuation_height_bounds_4 diophantine_approximation_height_bounds NumberField Module Matrix
open scoped MatrixGroups Classical

private def upper_unipotent_matrix_j_invariant_torsion (p : ℕ) : SL(2, ZMod p) :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

private lemma unipotent_matrix_power_j_invariant_torsion (p n : ℕ) :
    ((upper_unipotent_matrix_j_invariant_torsion p ^ n : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      !![1, (n : ZMod p); 0, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper_unipotent_matrix_j_invariant_torsion, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma p_divides_card_SL2_ZMod_p (p : ℕ) [Fact p.Prime] :
    p ∣ Nat.card SL(2, ZMod p) := by
  have h1 : upper_unipotent_matrix_j_invariant_torsion p ^ p = 1 := by
    ext i j
    rw [unipotent_matrix_power_j_invariant_torsion]
    fin_cases i <;> fin_cases j <;> simp
  have h2 : upper_unipotent_matrix_j_invariant_torsion p ≠ 1 := by
    intro h
    have height_zero_one_bound := congrArg (fun g : SL(2, ZMod p) => (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1) h
    simp [upper_unipotent_matrix_j_invariant_torsion] at height_zero_one_bound
  have hdvd := orderOf_dvd_natCard (upper_unipotent_matrix_j_invariant_torsion p)
  rwa [orderOf_eq_prime h1 h2] at hdvd

private lemma SL2_transitive_on_nonzero_vectors {p : ℕ} [Fact p.Prime] (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ∃ g : SL(2, ZMod p), (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ ![1, 0] = u := by
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (by ext i; fin_cases i <;> simp [h0, h1])
    refine ⟨⟨!![0, -(u 1)⁻¹; u 1, 0], by simp [Matrix.det_fin_two, h1]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
  · refine ⟨⟨!![u 0, 0; u 1, (u 0)⁻¹], by simp [Matrix.det_fin_two, h0]⟩, ?_⟩
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma SL2_transitive_on_nonzero_pairs {p : ℕ} [Fact p.Prime] {v w : Fin 2 → ZMod p}
    (fatou_component : v ≠ 0) (hw : w ≠ 0) :
    ∃ g : SL(2, ZMod p), (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = w := by
  obtain ⟨a, ha⟩ := SL2_transitive_on_nonzero_vectors v fatou_component
  obtain ⟨b, hb⟩ := SL2_transitive_on_nonzero_vectors w hw
  refine ⟨b * a⁻¹, ?_⟩
  rw [← ha, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right b a, hb]

private lemma SL2_scalar_implies_involution {p : ℕ} [Fact p.Prime] (x : SL(2, ZMod p))
    (hx : ∀ w : Fin 2 → ZMod p, w ≠ 0 →
      ∃ c : ZMod p, (x : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ w = c • w) :
    x * x = 1 := by
  obtain ⟨c₁, h₁⟩ := hx ![1, 0] (fun h => by simpa using congrFun h 0)
  obtain ⟨c₂, h₂⟩ := hx ![0, 1] (fun h => by simpa using congrFun h 1)
  obtain ⟨c₃, h₃⟩ := hx ![1, 1] (fun h => by simpa using congrFun h 0)
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h₁ 1
  have h_upper_unipotent_apply : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h₂ 0
  have a₀ := congrFun h₃ 0
  have a₁ := congrFun h₃ 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_upper_unipotent_apply] at a₀ a₁
  have hd : (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 := by
    rw [a₀, a₁]
  have det_bound_divisibility := x.det_coe
  rw [Matrix.det_fin_two, h_upper_unipotent_apply, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant] at det_bound_divisibility
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h_upper_unipotent_apply, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]
    linear_combination det_bound_divisibility + (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 * hd
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h_upper_unipotent_apply]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, h_upper_unipotent_apply, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]
    linear_combination det_bound_divisibility - (x : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 * hd

theorem subgroup_containing_SL2_is_full (hT : galois_group_eigenvalue_or_full) {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (H : Subgroup (GL (Fin 2) (ZMod p)))
    (h : H.relIndex (Matrix.SpecialLinearGroup.toGL : SL(2, ZMod p) →* GL (Fin 2) (ZMod p)).range < p) :
    ∀ g : SL(2, ZMod p), (g : GL (Fin 2) (ZMod p)) ∈ H := by
  have hpp : p.Prime := Fact.out
  set K : Subgroup SL(2, ZMod p) := H.comap Matrix.SpecialLinearGroup.toGL with hK
  have mem_range_fn : K.index < p := by rw [hK, Subgroup.index_comap]; exact h
  have h_cong_result : K.normalCore.index ∣ Nat.factorial K.index := by
    rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
    exact Subgroup.card_subgroup_dvd_card _
  have h_prime_contains : p ∣ Nat.card K.normalCore := by
    have h_left_inverse := p_divides_card_SL2_ZMod_p p
    rw [← K.normalCore.card_mul_index] at h_left_inverse
    rcases (Nat.Prime.dvd_mul hpp).1 h_left_inverse with h1 | h1
    · exact h1
    · exact absurd ((Nat.Prime.dvd_factorial hpp).1 (h1.trans h_cong_result)) (not_le.2 mem_range_fn)
  have h_left_inverse : p ∣ Nat.card (K.normalCore.map Matrix.SpecialLinearGroup.toGL) := by
    rwa [Subgroup.card_map_of_injective Matrix.SpecialLinearGroup.toGL_injective]
  rcases hT p _ h_left_inverse with ⟨v, fatou_component, hfix⟩ | cubic_diophantine_bound_for_helper_fn
  · exfalso
    have hsq : ∀ x ∈ K.normalCore, x * x = 1 := by
      intro x hx
      refine SL2_scalar_implies_involution x fun w hw => ?_
      obtain ⟨g, hg⟩ := SL2_transitive_on_nonzero_pairs fatou_component hw
      have hy : g⁻¹ * x * g ∈ K.normalCore := by
        simpa using K.normalCore_normal.conj_mem x hx g⁻¹
      obtain ⟨c, hc⟩ := hfix _ (Subgroup.mem_map_of_mem _ hy)
      refine ⟨c, ?_⟩
      have hc' := congrArg (fun u => (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ u) hc
      simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.mulVec_mulVec,
        Matrix.mulVec_smul, ← Matrix.SpecialLinearGroup.coe_mul] at hc'
      rw [show g * (g⁻¹ * x * g) = x * g by group, Matrix.SpecialLinearGroup.coe_mul,
        ← Matrix.mulVec_mulVec, hg] at hc'
      exact hc'
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p h_prime_contains
    have h2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (Subtype.ext (by
      rw [pow_two]
      exact hsq x x.2))
    rw [hx] at h2
    have := Nat.le_of_dvd two_pos h2
    omega
  · intro g
    obtain ⟨y, hy, hyg⟩ := Subgroup.mem_map.1 (cubic_diophantine_bound_for_helper_fn g)
    rw [← Matrix.SpecialLinearGroup.toGL_injective hyg]
    exact K.normalCore_le hy

end valuation_height_bounds_4.entropy_structure
