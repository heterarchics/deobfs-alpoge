module
public import Proofs.resultant_height_bounds_3

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

private lemma bound_monotone_in_constant {F : Type} [Field F] [NumberField F] {f : ℚ[X]} {ε C C' : ℝ} (h : C ≤ C')
    (H : vojta_inequality_for_field F f ε C) : vojta_inequality_for_field F f ε C' :=
  fun x hx => (H x hx).trans (by linarith)

private lemma height_bound_implies_approximation_valuation_height_bounds_5 {F : Type} [Field F] [NumberField F] {δ K : ℝ} (hδ : 0 < δ)
    (H : ∀ y : F, y ≠ 0 → y ≠ 1 → ht y ≤ (1 + δ) * normalized_varying_places_height y + K) : height_bound_property_valuation_height_bounds_5_3 F δ (K / (1 + δ)) := by
  intro y hy0 hy1
  have h1 : (1 + δ) ≠ 0 := by positivity
  rw [mul_add, mul_div_cancel₀ K h1]
  exact H y hy0 hy1

private lemma discriminant_log_nonneg_valuation_height_bounds_5 (F : Type) [Field F] [NumberField F] : 0 ≤ log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)

private lemma inverse_succ_pos (m : ℕ) : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity

def compose_DCA_with_A_valuation_height_bounds_5 (D C : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ → ℕ) (e H d n : ℕ) : ℕ := A d (D e H n) + C e H n

def compose_DC_with_Cprime (D C : ℕ → ℕ → ℕ → ℕ) (C' : ℕ → ℕ → ℕ) (e H d n : ℕ) : ℕ := C' d (D e H n) + C e H n

def compose_DC_with_K (D C : ℕ → ℕ → ℕ → ℕ) (K : ℕ → ℕ) (e H n : ℕ) : ℕ := K (D e H n) + C e H n

theorem compose_DCA_preserves_bound {D C : ℕ → ℕ → ℕ → ℕ} {A : ℕ → ℕ → ℕ} (hM : diophantine_approximation_bound_valuation_height_bounds_5_2 D C)
    (hA : ∀ d m : ℕ, extended_graph_type d (1 / ((m : ℝ) + 1)) (A d m)) : multiplicative_height_bound_valuation_height_bounds_5 (compose_DCA_with_A_valuation_height_bounds_5 D C A) := by
  intro f hf H d n hH F _ _ hd
  set m := D f.natDegree H n
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_det_eq_6
  have hδ : 0 < δ := inverse_succ_pos m
  set L := log |(discr F : ℝ)|
  have hL : 0 ≤ L := discriminant_log_nonneg_valuation_height_bounds_5 F
  have habc : height_bound_property_valuation_height_bounds_5_3 F δ ((A d m : ℝ) * (1 + L) / (1 + δ)) := height_bound_implies_approximation_valuation_height_bounds_5 hδ (hA d m F hd)
  refine bound_monotone_in_constant ?_ (hM f hf H n hH F _ habc)
  have h1 : (A d m : ℝ) * (1 + L) / (1 + δ) ≤ (A d m : ℝ) * (1 + L) :=
    div_le_self (by positivity) (by linarith)
  have h2 : (C f.natDegree H n : ℝ) ≤ (C f.natDegree H n : ℝ) * (1 + L) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  simp only [compose_DCA_with_A_valuation_height_bounds_5, Nat.cast_add]
  nlinarith

theorem compose_DC_Cprime_preserves_bound {D C : ℕ → ℕ → ℕ → ℕ} {C' : ℕ → ℕ → ℕ} (hM : diophantine_approximation_bound_valuation_height_bounds_5_2 D C)
    (hC : ∀ d m : ℕ, height_bound_property_diophantine_approximation_height_bounds d (1 / ((m : ℝ) + 1)) (C' d m)) : additive_height_bound (compose_DC_with_Cprime D C C') := by
  intro f hf H d n hH F _ _ hd
  set m := D f.natDegree H n
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_det_eq_6
  have hδ : 0 < δ := inverse_succ_pos m
  set L := log |(discr F : ℝ)|
  have habc : height_bound_property_valuation_height_bounds_5_3 F δ (L / d + (C' d m : ℝ) / (1 + δ)) := by
    intro y hy0 hy1
    have h1 : (1 + δ) ≠ 0 := by positivity
    have := hC d m F hd y hy0 hy1
    rw [← add_assoc, mul_add (1 + δ) _ ((C' d m : ℝ) / (1 + δ)), mul_div_cancel₀ _ h1]
    linarith
  refine bound_monotone_in_constant ?_ (hM f hf H n hH F _ habc)
  have h1 : (C' d m : ℝ) / (1 + δ) ≤ (C' d m : ℝ) := div_le_self (by positivity) (by linarith)
  simp only [compose_DC_with_Cprime, Nat.cast_add]
  linarith

theorem compose_DCK_preserves_bound {D C : ℕ → ℕ → ℕ → ℕ} (F : Type) [Field F] [NumberField F] {K : ℕ → ℕ}
    (hM : diophantine_approximation_bound_valuation_height_bounds_5_2 D C) (hK : height_inequality_bound_valuation_height_bounds_5_2 F K) : diophantine_approximation_simple F (compose_DC_with_K D C K) := by
  intro f hf H n hH
  set m := D f.natDegree H n
  set δ : ℝ := 1 / ((m : ℝ) + 1) with h_det_eq_6
  have hδ : 0 < δ := inverse_succ_pos m
  have habc : height_bound_property_valuation_height_bounds_5_3 F δ ((K m : ℝ) / (1 + δ)) := height_bound_implies_approximation_valuation_height_bounds_5 hδ (hK m)
  refine bound_monotone_in_constant ?_ (hM f hf H n hH F _ habc)
  have h1 : (K m : ℝ) / (1 + δ) ≤ (K m : ℝ) := div_le_self (by positivity) (by linarith)
  simp only [compose_DC_with_K, Nat.cast_add]
  linarith

private lemma computable_triple_projection :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ) := by
  have h3 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 := Computable.snd.comp (Computable.snd.comp Computable.snd)
  have h2 : Computable fun p : ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  exact Computable.fst.pair (h2.pair h3)

theorem compose_DCA_computable {D C : ℕ → ℕ → ℕ → ℕ} {A : ℕ → ℕ → ℕ}
    (hD : Computable fun p : ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2)
    (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hA : Computable₂ A) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => compose_DCA_with_A_valuation_height_bounds_5 D C A p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hD' : Computable fun p : ℕ × ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => D q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hD computable_triple_projection
  have hC'' : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => C q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hC computable_triple_projection
  have hA' : Computable fun p : ℕ × ℕ × ℕ × ℕ => A p.2.2.1 (D p.1 p.2.1 p.2.2.2) :=
    hA.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)) hD'
  exact (Primrec.nat_add.to_comp).comp hA' hC''

theorem compose_DC_Cprime_computable {D C : ℕ → ℕ → ℕ → ℕ} {C' : ℕ → ℕ → ℕ}
    (hD : Computable fun p : ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2)
    (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hC' : Computable₂ C') :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => compose_DC_with_Cprime D C C' p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hD' : Computable fun p : ℕ × ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => D q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hD computable_triple_projection
  have hC'' : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.2 :=
    Computable.comp (f := fun q : ℕ × ℕ × ℕ => C q.1 q.2.1 q.2.2)
      (g := fun p : ℕ × ℕ × ℕ × ℕ => ((p.1, p.2.1, p.2.2.2) : ℕ × ℕ × ℕ)) hC computable_triple_projection
  have hS : Computable fun p : ℕ × ℕ × ℕ × ℕ => C' p.2.2.1 (D p.1 p.2.1 p.2.2.2) :=
    hC'.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)) hD'
  exact (Primrec.nat_add.to_comp).comp hS hC''

theorem compose_DCK_computable {D C : ℕ → ℕ → ℕ → ℕ} {K : ℕ → ℕ}
    (hD : Computable fun p : ℕ × ℕ × ℕ => D p.1 p.2.1 p.2.2)
    (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => compose_DC_with_K D C K p.1 p.2.1 p.2.2 := by
  exact (Primrec.nat_add.to_comp).comp (hK.comp hD) hC

end valuation_height_bounds_4
