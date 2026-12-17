module
public import Proofs.witt_filtration_graded
public import Auxiliary.witt_vector_teichmuller

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.height_bound_implications.bounded_pole_structure
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem verschiebung_zero_downward {n m : ℕ} {w : WittVector p S} (h : n ≤ m) (hw : valuation_weight_filtration.witt_verschiebung_teichmuller.Z m w) :
    valuation_weight_filtration.witt_verschiebung_teichmuller.Z n w :=
  fun l hl => hw l (lt_of_lt_of_le hl h)

def verschiebung_zero_subgroup (n : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {w | valuation_weight_filtration.witt_verschiebung_teichmuller.Z n w}
  add_mem' hx hy := (valuation_weight_filtration.structure_sigma_decomposition_and_lattice.witt_vector_add_coeff_below hx hy).1
  zero_mem' l _ := by simp
  neg_mem' {w} hw := by
    have e := WittVector.eq_iterate_verschiebung hw
    intro l hl
    show (-w).coeff l = 0
    rw [e, ← iterate_map_neg]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hl

variable (p S) in
def verschiebung_valuation [CharP S p] : valuation_weight_filtration.step_function_structure_entropy_decomposition_determinant (WittVector p S) where
  F x := verschiebung_zero_subgroup (-x).toNat
  one l hl := by simp at hl
  mul {x y a b} ha hb := verschiebung_zero_downward (by omega) (valuation_weight_filtration.witt_verschiebung_teichmuller.Z.mul ha hb)

theorem verschiebung_valuation_monotone [CharP S p] : Monotone (verschiebung_valuation p S).F :=
  fun _ _ hxy _ hw => verschiebung_zero_downward (by omega) hw

theorem coeff_add_verschiebung_zero {n : ℕ} (x y : WittVector p S) (hy : valuation_weight_filtration.witt_verschiebung_teichmuller.Z n y) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  have if_then_pick : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have e := WittVector.select_add_select_not (fun l => l < n) x
  have h2 : valuation_weight_filtration.witt_verschiebung_teichmuller.Z n (WittVector.select (fun l => ¬ l < n) x) := fun l hl => by
    rw [if_then_pick, if_neg (not_not.2 hl)]
  have hs := valuation_weight_filtration.structure_sigma_decomposition_and_lattice.witt_vector_add_coeff_below h2 hy
  have ex : x + y = WittVector.select (fun l => l < n) x +
      (WittVector.select (fun l => ¬ l < n) x + y) := by
    rw [← add_assoc, e]
  have hd : ∀ l, (WittVector.select (fun l => l < n) x).coeff l = 0 ∨
      (WittVector.select (fun l => ¬ l < n) x + y).coeff l = 0 := by
    intro l
    by_cases hl : l < n
    · exact Or.inr (hs.1 l hl)
    · left; rw [if_then_pick, if_neg hl]
  rw [ex, WittVector.coeff_add_of_disjoint (h := hd), hs.2, if_then_pick, if_then_pick, if_neg (lt_irrefl n),
    if_pos (lt_irrefl n), zero_add]

theorem sum_coeff_verschiebung_zero {ι : Type} (s : Finset ι) (f : ι → WittVector p S) (n : ℕ)
    (h : ∀ i ∈ s, valuation_weight_filtration.witt_verschiebung_teichmuller.Z n (f i)) :
    valuation_weight_filtration.witt_verschiebung_teichmuller.Z n (∑ i ∈ s, f i) ∧ (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun l _ => by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have ha := valuation_weight_filtration.structure_sigma_decomposition_and_lattice.witt_vector_add_coeff_below (h i (Finset.mem_insert_self i s)) hs.1
    exact ⟨ha.1, by rw [ha.2, hs.2]⟩

theorem coeff_mul_verschiebung_zero [CharP S p] {n : ℕ} (z w : WittVector p S) (hw : valuation_weight_filtration.witt_verschiebung_teichmuller.Z n w) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  have e := WittVector.eq_iterate_verschiebung hw
  set u := w.shift n
  have hu : w.coeff n = u.coeff 0 := by
    rw [e]; simpa using WittVector.iterate_verschiebung_coeff u n 0
  have hm := WittVector.iterate_verschiebung_mul z u 0 n
  simp only [Function.iterate_zero, id_eq, zero_add] at hm
  have hc := WittVector.iterate_verschiebung_coeff
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[n] z * u) n 0
  rw [zero_add] at hc
  rw [hu, e, hm, hc, WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff]

theorem eval2_coeff0_verschiebung_truncation {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S) (a : σ → WittVector p S)
    (Q : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c (fun i => valuation_weight_filtration.structure_sigma_decomposition_and_lattice.sqrt_eight_lambda_eta j (a i)) Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
  have h : WittVector.truncate (j + 1) (eval₂ c (fun i => valuation_weight_filtration.structure_sigma_decomposition_and_lattice.sqrt_eight_lambda_eta j (a i)) Q) =
      WittVector.truncate (j + 1) (eval₂ c a Q) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext i
    exact valuation_weight_filtration.structure_sigma_decomposition_and_lattice.truncate_above_truncate_id j (a i)
  exact valuation_weight_filtration.witt_truncate_eq_iff.1 h 0 (Nat.zero_le j)

theorem sub_truncation_coefficients (a : WittVector p S) (j : ℕ) :
    valuation_weight_filtration.witt_verschiebung_teichmuller.Z (j + 1) (a - valuation_weight_filtration.structure_sigma_decomposition_and_lattice.sqrt_eight_lambda_eta j a) ∧ (a - valuation_weight_filtration.structure_sigma_decomposition_and_lattice.sqrt_eight_lambda_eta j a).coeff (j + 1) = a.coeff (j + 1) := by
  have if_then_pick : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have pred_trace : valuation_weight_filtration.structure_sigma_decomposition_and_lattice.sqrt_eight_lambda_eta j a = WittVector.select (fun l => l ≤ j) a := by
    ext l
    rw [if_then_pick]
    simp [valuation_weight_filtration.structure_sigma_decomposition_and_lattice.sqrt_eight_lambda_eta]
  have e := WittVector.select_add_select_not (fun l => l ≤ j) a
  have hd : a - valuation_weight_filtration.structure_sigma_decomposition_and_lattice.sqrt_eight_lambda_eta j a = WittVector.select (fun l => ¬ l ≤ j) a := by
    rw [pred_trace]
    calc a - WittVector.select (fun l => l ≤ j) a
        = (WittVector.select (fun l => l ≤ j) a + WittVector.select (fun l => ¬ l ≤ j) a) -
            WittVector.select (fun l => l ≤ j) a := by rw [e]
      _ = WittVector.select (fun l => ¬ l ≤ j) a := add_sub_cancel_left _ _
  rw [hd]
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [if_then_pick, if_neg (by omega)]
  · rw [if_then_pick, if_pos (by omega)]

end bounded_height_framework_2.height_bound_implications.bounded_pole_structure

open MvPolynomial bounded_height_framework_2.height_bound_implications.bounded_pole_structure in
theorem bounded_height_framework_2.height_bound_implications.bounded_pole_structure.witt_vector_main_result_2 : ∀ (p : ℕ) [Fact p.Prime], bounded_height_framework_2.height_bound_implications.bounded_pole_structure.implies_coefficient_recursion p := by
  intro p _
  unfold bounded_height_framework_2.height_bound_implications.bounded_pole_structure.implies_coefficient_recursion bounded_height_framework_2.height_bound_implications.bounded_pole_structure.coeff_recursion_formula
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => valuation_weight_filtration.structure_sigma_decomposition_and_lattice.sqrt_eight_lambda_eta j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have morphism_evaluation_at_points : ∀ i, valuation_weight_filtration.witt_verschiebung_teichmuller.Z (j + 1) (h i) := fun i => (sub_truncation_coefficients (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (verschiebung_valuation p S) 0 (j + 1) P.totalDegree t h P verschiebung_valuation_monotone
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      verschiebung_zero_downward (by simp) (morphism_evaluation_at_points i)⟩) le_rfl).2
  have h_sum_eq_3 : t + h = a := by funext i; simp [hh]
  rw [h_sum_eq_3] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have eval_eq_one : valuation_weight_filtration.witt_verschiebung_teichmuller.Z (j + 2) R := verschiebung_zero_downward (by simp; omega) hT'
  have log_height_bound_2 : ∀ i ∈ (Finset.univ : Finset σ), valuation_weight_filtration.witt_verschiebung_teichmuller.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => verschiebung_zero_downward (by simp) (valuation_weight_filtration.witt_verschiebung_teichmuller.Z.mul (i := 0) (fun l hl => absurd hl (Nat.not_lt_zero l)) (morphism_evaluation_at_points i))
  have hsum := sum_coeff_verschiebung_zero Finset.univ _ (j + 1) log_height_bound_2
  have hY := valuation_weight_filtration.structure_sigma_decomposition_and_lattice.witt_vector_add_coeff_below hsum.1 (verschiebung_zero_downward (by omega) eval_eq_one)
  have eisenstein_e2 : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [eisenstein_e2, coeff_add_verschiebung_zero _ _ hY.1, hY.2, hsum.2, eval_eq_one (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_mul_verschiebung_zero _ _ (morphism_evaluation_at_points i), ht, eval2_coeff0_verschiebung_truncation, (sub_truncation_coefficients (a i) j).2]
