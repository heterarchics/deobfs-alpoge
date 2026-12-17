import Proofs.minkowski_extension_data

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module NumberField special_subvariety_dynamical_conjectures
open scoped Classical

namespace place_nonnegativity_height

theorem sup_eq_sup_nonzero {E κ : Type} [Field E] [Finite κ] (b : κ → E) (i₀ : κ) (h₀ : b i₀ ≠ 0)
    (w : E → ℝ) (hw0 : w 0 = 0) (hw : ∀ x, 0 ≤ w x) :
    ⨆ i, w (b i) = ⨆ j : {j // b j ≠ 0}, w (b j) := by
  have : Nonempty κ := ⟨i₀⟩
  have : Nonempty {j // b j ≠ 0} := ⟨⟨i₀, h₀⟩⟩
  refine le_antisymm (ciSup_le fun j => ?_) (ciSup_le fun j => Finite.le_ciSup_of_le j.1 le_rfl)
  rcases eq_or_ne (b j) 0 with h | h
  · rw [h, hw0]
    exact (hw _).trans (Finite.le_ciSup_of_le ⟨i₀, h₀⟩ le_rfl)
  · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl

theorem finite_place_nonneg_place_nonnegativity_height {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (x : E) :
    0 ≤ v x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · exact (FinitePlace.pos_iff.mpr h).le

theorem infinite_place_nonneg_place_nonnegativity_height {E : Type} [Field E] (v : InfinitePlace E) (x : E) : 0 ≤ v x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · exact (InfinitePlace.pos_iff.mpr h).le

theorem sum_index_identity {E κ : Type} [Field E] [NumberField E] [Finite κ] (b : κ → E) (hb : b ≠ 0) :
    (Function.support fun v : FinitePlace E => Real.log (⨆ i, v (b i))).Finite ∧
    ∑ v : InfinitePlace E, (v.mult : ℝ) * Real.log (⨆ i, v (b i)) +
      ∑ᶠ v : FinitePlace E, Real.log (⨆ i, v (b i)) = Height.logHeight b := by
  obtain ⟨i₀, h₀⟩ := Function.ne_iff.mp hb
  have : Nonempty κ := ⟨i₀⟩
  have : Nonempty {j // b j ≠ 0} := ⟨⟨i₀, h₀⟩⟩
  have hpf : ∀ v : FinitePlace E, 0 < ⨆ i, v (b i) := fun v =>
    (FinitePlace.pos_iff.mpr h₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)
  have hpi : ∀ v : InfinitePlace E, 0 < ⨆ i, v (b i) := fun v =>
    (InfinitePlace.pos_iff.mpr h₀).trans_le (Finite.le_ciSup_of_le i₀ le_rfl)
  have heq : (fun v : FinitePlace E => ⨆ i, v (b i)) =
      fun v => ⨆ j : {j // b j ≠ 0}, v (b j) :=
    funext fun v => sup_eq_sup_nonzero b i₀ h₀ (fun x => v x) (by simp) (finite_place_nonneg_place_nonnegativity_height v)
  have hfin : (Function.mulSupport fun v : FinitePlace E => ⨆ i, v (b i)).Finite := by
    rw [heq]
    exact Function.HasFiniteMulSupport.iSup (f := fun (j : {j // b j ≠ 0}) (v : FinitePlace E) =>
      v (b j.1)) fun j => FinitePlace.hasFiniteMulSupport j.2
  have hsub : (Function.support fun v : FinitePlace E => Real.log (⨆ i, v (b i))) ⊆
      Function.mulSupport fun v : FinitePlace E => ⨆ i, v (b i) := by
    intro v frame_derivative_formula
    simp only [Function.mem_support, Function.mem_mulSupport] at frame_derivative_formula ⊢
    intro h1
    exact frame_derivative_formula (by rw [h1, Real.log_one])
  have hP : 0 < ∏ᶠ v : FinitePlace E, ⨆ i, v (b i) := by
    rw [finprod_eq_prod _ hfin]
    exact Finset.prod_pos fun v _ => hpf v
  refine ⟨hfin.subset hsub, ?_⟩
  rw [Height.logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hb,
    Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hpi v) _).ne' hP.ne',
    Real.log_prod (fun v _ => (pow_pos (hpi v) _).ne'), Real.log_finprod hpf]
  simp only [Real.log_pow]

theorem option_sup_decompose {ι : Type} [Finite ι] (f : ι → ℝ) (g : Option ι → ℝ)
    (hn : g none = 1) (hs : ∀ i, g (some i) = f i) : ⨆ o, g o = max 1 (⨆ i, f i) := by
  refine le_antisymm (ciSup_le fun o => ?_) (max_le ?_ ?_)
  · cases o with
    | none => rw [hn]; exact le_max_left _ _
    | some i => rw [hs]; exact (Finite.le_ciSup_of_le i le_rfl).trans (le_max_right _ _)
  · exact Finite.le_ciSup_of_le none hn.ge
  · rcases isEmpty_or_nonempty ι with hι | hι
    · rw [Real.iSup_of_isEmpty]
      exact zero_le_one.trans (Finite.le_ciSup_of_le none hn.ge)
    · exact ciSup_le fun i => Finite.le_ciSup_of_le (some i) (hs i).ge

end place_nonnegativity_height

theorem place_nonnegativity_height : height_degree_implies_extended_height := by
  intro hrel E _ _ _ T ι _ a ha
  choose c hc using ha
  obtain rfl : a = fun i => up (c i) := funext fun i => (hc i).symm
  have hfi : ∀ v (i : ι), T.fin v (up (c i)) = v (c i) := fun v i => T.finite_homogeneous_polynomial_vanishing v (c i)
  have opaque_X_property_from_group_data : ∀ v (i : ι), T.inf v (up (c i)) = v (c i) := fun v i => T.inf_eq v (c i)
  let c' : Option ι → E := fun o => o.elim 1 c
  have h_ratio_bound_7 : c' ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have h_elim_eq : (fun o : Option ι => o.elim 1 fun i => up (c i)) = fun o => up (c' o) := by
    funext o; cases o <;> simp [c']
  have hfo : ∀ v : FinitePlace E, ⨆ o, v (c' o) = max 1 (⨆ i, v (c i)) := fun v =>
    place_nonnegativity_height.option_sup_decompose _ _ (by simp [c']) (fun i => by simp [c'])
  have fiber_card_bound_2 : ∀ v : InfinitePlace E, ⨆ o, v (c' o) = max 1 (⨆ i, v (c i)) := fun v =>
    place_nonnegativity_height.option_sup_decompose _ _ (by simp [c']) (fun i => by simp [c'])
  obtain ⟨hS', h_k_exists⟩ := place_nonnegativity_height.sum_index_identity c' h_ratio_bound_7
  simp only [hfo, fiber_card_bound_2] at hS' h_k_exists
  refine ⟨fun ha0 => ?_, ?_, ?_⟩
  · have hc0 : c ≠ 0 := fun h => ha0 (by funext i; simp [h])
    obtain ⟨hS, hE⟩ := place_nonnegativity_height.sum_index_identity c hc0
    refine ⟨by simpa only [hfi] using hS, ?_⟩
    simp only [Ext.sum_phi, hfi, opaque_X_property_from_group_data]
    rw [hE, hrel E ι c]
  · simpa only [hfi] using hS'
  · simp only [Ext.sum_phi, hfi, opaque_X_property_from_group_data, ht]
    rw [h_elim_eq, ← hrel E (Option ι) c', ← h_k_exists]

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
