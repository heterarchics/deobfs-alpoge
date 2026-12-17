import Proofs.diophantine_axiom_framework
import Proofs.graded_system_determinant

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace ideal_saturation_main_theorems
namespace spec_condition_a

variable {N n a e : ℕ} {A k : Type} [CommRing A] [Field k]

theorem gl_one_section_exists (φ : A →+* k) (t : k) (x : Fin N → k) {g : exponential_map_posdef N A} {d : ℕ} (h : g.IsHomogeneous d) :
    eval₂ φ (t • x) g = t ^ d * eval₂ φ x g := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i, m i = d := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h (mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem extend_derivations_to_adjoin (γ : atom_collection N n a A) (φ : A →+* k) (x : Fin N → k) (w : Fin (n + 1) → Fin N → k)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) (c : k) :
    Val e γ φ x (fun i => ∑ j, M i j • w j) c ↔ Val e γ φ x w (c * M.det ^ a) := by
  have key : ∀ S : Fin a → Fin (n + 1) → Fin N,
      ∏ t, (Matrix.of fun i j => (∑ j', M i j' • w j') (S t j)).det =
        M.det ^ a * ∏ t, (Matrix.of fun i j => w i (S t j)).det := by
    intro S
    have hm : ∀ t, (Matrix.of fun i j => (∑ j', M i j' • w j') (S t j)) = M * Matrix.of fun i j => w i (S t j) :=
      fun t => Matrix.ext fun i j => by simp [Matrix.mul_apply, Finset.sum_apply, smul_eq_mul]
    simp only [hm, Matrix.det_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [Val, key]
  refine forall_congr' fun l => forall_congr' fun S => ?_
  constructor <;> intro h <;> rw [h] <;> ring

end spec_condition_a

theorem flat_implies_valuation_axiom_system : valuation_axiom_system := by
  intro N n a e A k _ _ γ φ x w
  refine ⟨fun M c => spec_condition_a.extend_derivations_to_adjoin γ φ x w M c, fun hx hw c c' hc hc' => ?_, fun b I hI => ⟨fun c t hc l S => ?_, fun h_main_implication_7 hF => ?_⟩⟩
  · obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
      by_contra h
      push_neg at h
      exact hx (funext h)
    obtain ⟨s, hs⟩ := differentiability_determinant.mod_index hw
    have h1 := hc l fun _ => s
    have h2 := hc' l fun _ => s
    beta_reduce at h1 h2
    have kernel_nonzero : x l ^ e * ∏ _t : Fin a, (Matrix.of fun i j => w i (s j)).det ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hl) (Finset.prod_ne_zero_iff.2 fun _ _ => hs)
    exact mul_right_cancel₀ kernel_nonzero (by linear_combination h2 - h1)
  · have hdt : ∀ u : Fin a, (Matrix.of fun i j => t * w i (S u j)).det =
        t ^ (n + 1) * (Matrix.of fun i j => w i (S u j)).det := fun u => by
      rw [show (Matrix.of fun i j => t * w i (S u j)) = t • Matrix.of fun i j => w i (S u j) by
        ext i j; simp, Matrix.det_smul, Fintype.card_fin]
    rw [spec_condition_a.gl_one_section_exists φ t x (hI.1 l S), hc l S]
    simp only [Pi.smul_apply, smul_eq_mul, hdt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    ring
  · obtain ⟨kronecker_delta_index, c0, theorem_homogeneous_map_transfer_and_scaling, zero_is_symplectic, hc0, cons_le_sum_pairs⟩ := hI.2 k φ x h_main_implication_7.1 h_main_implication_7.2
    obtain ⟨span_commutes, span_power_commutes⟩ := hF
    have hmem : ∀ i, w i ∈ Submodule.span k (Set.range kronecker_delta_index) := fun i => by
      have h : w i ∈ (Submodule.span k (Set.range w) : Set (Fin N → k)) := Submodule.subset_span ⟨i, rfl⟩
      rw [span_power_commutes, ← zero_is_symplectic] at h
      exact h
    choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (hmem i)
    have det_bound_divisibility : (Matrix.of M).det ≠ 0 := by
      intro h0
      obtain ⟨v, ratio_le_sum_cross, norm_bound_4⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
      have e1 : ∑ i, v i • w i = ∑ j, (∑ i, v i * M i j) • kronecker_delta_index j := by
        simp only [← hM, Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
      have e2 : ∀ j, ∑ i, v i * M i j = 0 := fun j => by
        simpa [Matrix.vecMul, dotProduct] using congrFun norm_bound_4 j
      have phi_preserves_sum_condition : ∑ i, v i • w i = 0 := by
        rw [e1]
        simp [e2]
      exact ratio_le_sum_cross (funext fun i => Fintype.linearIndependent_iff.1 span_commutes v phi_preserves_sum_condition i)
    have hd : (Matrix.of M).det ^ a ≠ 0 := pow_ne_zero _ det_bound_divisibility
    refine ⟨c0 / (Matrix.of M).det ^ a, div_ne_zero hc0 hd, ?_⟩
    have hw : w = fun i => ∑ j, Matrix.of M i j • kronecker_delta_index j := funext fun i => (hM i).symm
    have hq : c0 / (Matrix.of M).det ^ a * (Matrix.of M).det ^ a = c0 := by field_simp
    rw [hw]
    refine (spec_condition_a.extend_derivations_to_adjoin (e := e) γ φ x kronecker_delta_index (Matrix.of M) _).2 ?_
    rw [hq]
    exact cons_le_sum_pairs

end ideal_saturation_main_theorems
